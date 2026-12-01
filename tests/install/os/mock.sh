# A mock OS dependent installation script, for the tests of install.sh. Its
# system "installs" a tool by the creation of a stub in $MOCK_BIN. The
# variables below select its behaviour.
#   MOCK_EXTRA_REQUIREMENTS   the further requirements, for instance mock_sdk
#   MOCK_INSTALL_FAIL         the requirements whose installation fails
#   MOCK_UNINSTALL_FAIL       the requirements whose removal fails

. "$MOCK_TESTS/stubs.sh"

os_requirements() {
  echo "${MOCK_EXTRA_REQUIREMENTS:-}"
}

os_requirement_title() {
  case $1 in
    mock_sdk) echo "the SDK of the mock system" ;;
    *) echo "$1" ;;
  esac
}

os_check() {
  case $1 in
    mock_sdk) mock-sdk > /dev/null 2>&1 || { echo "the command mock-sdk is not available"; return 1; } ;;
    *) echo "the mock system does not know $1"; return 1 ;;
  esac
}

os_install_plan() {
  echo "create a stub of $1 in the directory of the mock system"
}

os_install() {
  case " ${MOCK_INSTALL_FAIL:-} " in
    *" $1 "*) echo "    the mock system fails to install $1"; return 1 ;;
  esac
  echo "os_install $1" >> "$MOCK_STATE/install.calls"
  case $1 in
    mock|other) : > "$MOCK_STATE/vm-provider-installed" ;;
    *) mock_stub "$1" ;;
  esac
}

os_uninstall_plan() {
  echo "remove the stub of $1 from the directory of the mock system"
}

os_uninstall() {
  case " ${MOCK_UNINSTALL_FAIL:-} " in
    *" $1 "*) echo "    the mock system fails to remove $1"; return 1 ;;
  esac
  echo "os_uninstall $1" >> "$MOCK_STATE/uninstall.calls"
  case $1 in
    mock|other) rm -f "$MOCK_STATE/vm-provider-installed" ;;
    elan) rm -f "$MOCK_BIN/elan" "$MOCK_BIN/lake" "$MOCK_BIN/lean" ;;
    libcurl) rm -f "$MOCK_BIN/curl-config" ;;
    mock_sdk) rm -f "$MOCK_BIN/mock-sdk" ;;
    *) rm -f "$MOCK_BIN/$1" ;;
  esac
}

os_diagnose() {
  if grep -q "MOCK-OS-ERROR" "$1"; then
    diagnosis "The mock system refused the build." "Select another behaviour of the mock system."
  fi
}

os_vm_image() {
  case $1 in
    mock) echo "image-of-the-mock-system" ;;
  esac
}
