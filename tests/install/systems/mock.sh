# The values of the mock system, for tests/install/run.sh. The mock system
# stands for a real system. Its bindings are in tests/install/mock_harness.sh.

SYS_NAME=mock

# A new mock system holds git and cc alone.
SYS_NEW="git cc"
SYS_MISSING_IDS="elan libcurl python3 openssl"
SYS_MISSING="elan, with lake and lean on the PATH
libcurl 7.85.0 or later with TLS support, its headers and curl-config
python3 with the ssl module
openssl"
SYS_PLANS="create a stub of elan
create a stub of libcurl
create a stub of python3
create a stub of openssl"
SYS_UNINSTALL_PLAN="remove the stub of elan"

# The tool that the state but_one lacks, and the tool of a failed
# installation or removal.
SYS_ONE_TITLE="openssl"
SYS_FAIL=libcurl

SYS_EXTRA_ID=mock_sdk
SYS_EXTRA_TITLE="the SDK of the mock system"
SYS_OS_DIAGNOSIS="The mock system refused the build"
SYS_TEST_FAIL_TEXT="FAIL book hk_art_40"

SYS_IMAGE=image-of-the-mock-system
SYS_PROVIDER=mock
SYS_PROVIDER_TITLE="the mock provider"
SYS_PROVIDER_PLAN="create a stub of mock"
SYS_VM_CONFIG="size     none"

# The mock scripts that stand for other systems.
SYS_INCOMPLETE=mock_checkonly
SYS_OTHER_SCRIPT=mock_checkonly
SYS_HOST=mock_checkonly
SYS_HOST_SCRIPT=mock_checkonly

SYS_HARNESS=mock_harness.sh

# The mock system has every feature.
sys_lacks() {
  return 1
}

sys_new() {
  begin "$1" new
}

sys_case() {
  CASE=$1
  CASES=$((CASES + 1))
}

sys_run() {
  INPUT=$1; shift
  ARGS="$*"
  run
}

sys_end() {
  :
}
