#!/bin/sh
# The real tasks of Linux, for the bindings of tests/install/real_harness.sh.
# The harness runs this file inside the virtual machine, in the directory of
# the source.
#
# Usage: sh tests/install/systems/linux_guest.sh <command> [<argument>]
#   init            records the packages of the new system
#   state <state>   puts the system in the state ready, new, bare or but_one
#   fault <fault>   causes a real fault
#   repair          undoes every fault
#   probe           prints the requirements that the system holds
#
# The tasks use apt-get and the installer of elan themselves, apart from
# install.sh, so that a state does not depend on the script under test.

PACKAGES="gcc libc6-dev libcurl4-openssl-dev"
ELAN_INSTALLER=https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh
SNAPSHOT=$HOME/.adversarial-test-packages
SAVED_ELAN=$HOME/.adversarial-test-elan
PIN=/etc/apt/preferences.d/adversarial-test
BACKUP=.adversarial-test-backup

apt() {
  sudo env DEBIAN_FRONTEND=noninteractive apt-get -o DPkg::Lock::Timeout=300 -q "$@"
}

installed() {
  dpkg-query -W -f '${db:Status-Abbrev} ${binary:Package}\n' | awk '$1 == "ii" { print $2 }' | LC_ALL=C sort
}

clear_records() {
  rm -f "$HOME/.adversarial-install" "$HOME/.adversarial-install.apt"
}

# Removes each package that the new system did not hold, and elan. The first
# removal of elan keeps a copy, which a later state ready restores.
state_new() {
  repair
  now=$(mktemp)
  installed > "$now"
  extra=$(LC_ALL=C comm -13 "$SNAPSHOT" "$now" | tr '\n' ' ')
  rm -f "$now"
  # shellcheck disable=SC2086
  if [ -n "$extra" ]; then apt remove -y --purge $extra || return 1; fi
  if [ -d "$HOME/.elan" ]; then
    if [ -d "$SAVED_ELAN" ]; then rm -rf "$HOME/.elan"; else mv "$HOME/.elan" "$SAVED_ELAN"; fi
  fi
  clear_records
}

state_ready() {
  repair
  # shellcheck disable=SC2086
  apt install -y --no-install-recommends $PACKAGES || return 1
  if [ ! -d "$HOME/.elan" ]; then
    if [ -d "$SAVED_ELAN" ]; then
      cp -a "$SAVED_ELAN" "$HOME/.elan"
    else
      curl -sSf "$ELAN_INSTALLER" | sh -s -- -y --default-toolchain none || return 1
      "$HOME/.elan/bin/elan" toolchain install "$(cat lean-toolchain)" || return 1
      cp -a "$HOME/.elan" "$SAVED_ELAN"
    fi
  fi
  clear_records
}

# The file of libcurl that the link arguments name.
libcurl_file() {
  cc -print-file-name=libcurl.so 2> /dev/null
}

# Makes Lake compute its configuration and link the executables again.
forget_build() {
  rm -rf .lake/config .lake/build/bin
}

fault() {
  case $1 in
    # apt-get finds no candidate for the package of libcurl.
    install_fail)
      printf 'Package: libcurl4-openssl-dev\nPin: release *\nPin-Priority: -1\n' | sudo tee "$PIN" > /dev/null ;;
    # apt-get refuses the removal of a held package.
    uninstall_fail)
      sudo apt-mark hold libcurl4-openssl-dev ;;
    # The system holds curl-config but no file libcurl.so.
    build_link|build_os)
      file=$(libcurl_file)
      case $file in
        /*) echo "$file" > "$BACKUP.libcurl"; sudo mv "$file" "$file$BACKUP" ;;
        *) return 1 ;;
      esac
      forget_build ;;
    # A source file holds a line that is not Lean.
    build_unknown)
      cp Adversarial/Agent.lean "Agent.lean$BACKUP"
      printf '\nthis line is not Lean\n' >> Adversarial/Agent.lean ;;
    # An accepted file of the book holds a line that is not Lean.
    test_fail)
      cp book/results/hk_art_40.lean "hk_art_40.lean$BACKUP"
      printf '\nthis line is not Lean\n' >> book/results/hk_art_40.lean ;;
    *) echo "linux_guest.sh: no real task exists for the fault $1" >&2; return 1 ;;
  esac
}

repair() {
  sudo rm -f "$PIN"
  sudo apt-mark unhold libcurl4-openssl-dev > /dev/null 2>&1
  if [ -f "$BACKUP.libcurl" ]; then
    file=$(cat "$BACKUP.libcurl")
    if [ -e "$file$BACKUP" ]; then sudo mv "$file$BACKUP" "$file"; fi
    rm -f "$BACKUP.libcurl"
    forget_build
  fi
  if [ -f "Agent.lean$BACKUP" ]; then mv "Agent.lean$BACKUP" Adversarial/Agent.lean; fi
  if [ -f "hk_art_40.lean$BACKUP" ]; then mv "hk_art_40.lean$BACKUP" book/results/hk_art_40.lean; fi
  return 0
}

probe() {
  present=
  git --version > /dev/null 2>&1 && present="$present git"
  [ -x "$HOME/.elan/bin/elan" ] && present="$present elan"
  cc --version > /dev/null 2>&1 && present="$present cc"
  curl-config --version > /dev/null 2>&1 && present="$present libcurl"
  python3 -I -c "import ssl" > /dev/null 2>&1 && present="$present python3"
  openssl version > /dev/null 2>&1 && present="$present openssl"
  echo "${present# }"
}

case ${1:-} in
  init) [ -f "$SNAPSHOT" ] || installed > "$SNAPSHOT" ;;
  state)
    [ -f "$SNAPSHOT" ] || { echo "linux_guest.sh: run the command init first" >&2; exit 1; }
    case ${2:-} in
      new|bare) state_new ;;
      ready) state_ready ;;
      but_one) state_ready && apt remove -y --purge libcurl4-openssl-dev ;;
      *) echo "linux_guest.sh: unknown state '${2:-}'" >&2; exit 64 ;;
    esac ;;
  fault) fault "${2:-}" ;;
  repair) repair ;;
  probe) probe ;;
  *) echo "usage: sh linux_guest.sh init|state <state>|fault <fault>|repair|probe" >&2; exit 64 ;;
esac
