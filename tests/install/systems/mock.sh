# The mock system, for tests/install/run.sh. It stands for a real system in
# the universal framework. It uses the mock harness of
# tests/install/mock_harness.sh, which run.sh loads.

# A new mock system holds git and cc alone.
SYS_MISSING="elan, with lake and lean on the PATH
libcurl 7.85.0 or later with TLS support, its headers and curl-config
python3 with the ssl module
openssl"

SYS_PLANS="create a stub of elan
create a stub of libcurl
create a stub of python3
create a stub of openssl"

sys_new() {
  begin "$1" "git cc"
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
