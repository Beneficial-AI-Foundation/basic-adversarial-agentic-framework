# The values of Linux, for tests/install/run.sh. The cases run inside the
# virtual machine that install/os/linux.sh states. The real tasks of the
# states and of the faults are in tests/install/systems/linux_guest.sh.
#
# A new Ubuntu 24.04, from the template ubuntu-24.04 of Lima, lacks the three
# requirements below. It holds git, python3 with the ssl module and openssl.
# The runs that install/os/linux.md records measured both facts.

SYS_NAME=linux

SYS_NEW="git python3 openssl"
SYS_MISSING_IDS="elan cc libcurl"
SYS_MISSING="elan, with lake and lean on the PATH
a C compiler, as cc
libcurl 7.85.0 or later with TLS support, its headers and curl-config"
SYS_PLANS="download the installer of elan
install gcc and libc6-dev, through apt-get under sudo
install libcurl4-openssl-dev, through apt-get under sudo"
SYS_UNINSTALL_PLAN="run 'elan self uninstall'"

# The tool that the state but_one lacks, and the tool of a failed
# installation or removal.
SYS_ONE_TITLE="libcurl 7.85.0 or later"
SYS_FAIL=libcurl

SYS_OS_DIAGNOSIS="On Linux the link arguments hold the file of libcurl"
SYS_TEST_FAIL_TEXT="FAIL book/hk_art_40"

SYS_IMAGE="template:ubuntu-24.04"
SYS_PROVIDER=lima
SYS_PROVIDER_TITLE="Lima, with the command limactl"
SYS_VM_CONFIG="cpus     "

# The host of the virtual machine, which runs the real script of its system.
SYS_HOST=$HOST_SYSTEM
SYS_HOST_SCRIPT=

# Another OS dependent installation script of this repository, when one
# exists.
SYS_OTHER_SCRIPT=
for other in macos windows; do
  if [ -f "$ROOT/install/os/$other.sh" ]; then SYS_OTHER_SCRIPT=$other; break; fi
done

SYS_HARNESS=real_harness.sh

# Prints the reason why Linux lacks the feature $1, and returns 0 then.
sys_lacks() {
  case $1 in
    curl_old)
      echo "Ubuntu 24.04 offers no package of a libcurl below 7.85.0." ;;
    curl_notls)
      echo "Ubuntu 24.04 offers no package of a libcurl without TLS support." ;;
    extra_requirement)
      echo "Linux adds no requirement to the universal ones." ;;
    incomplete_script)
      echo "The OS dependent installation script of Linux defines every function." ;;
    other_script)
      [ -z "$SYS_OTHER_SCRIPT" ] || return 1
      echo "This branch holds no OS dependent installation script of another system." ;;
    build_config)
      echo "Under the toolchain v4.36.0 a corrupt configuration file gives the error 'invalid header', not the error of this case." ;;
    vm_stop_fail)
      echo "No real task makes Lima fail to shut a machine down." ;;
    provider_unready)
      echo "The real task removes Lima from the host, which needs the consent of the user of the host." ;;
    other_provider)
      echo "Lima is the only real provider." ;;
    other_host)
      [ "$SYS_HOST" = "$SYS_NAME" ] || return 1
      echo "The host is a Linux system itself." ;;
    *) return 1 ;;
  esac
}

. "$TESTS/systems/vm.sh"
