# A mock OS dependent installation script that installs nothing, for the tests
# of install.sh. It states one further requirement and no function os_install.

os_requirements() {
  echo "mock_sdk"
}

os_requirement_title() {
  echo "the SDK of the mock system"
}

os_check() {
  mock-sdk > /dev/null 2>&1 || { echo "the command mock-sdk is not available"; return 1; }
}
