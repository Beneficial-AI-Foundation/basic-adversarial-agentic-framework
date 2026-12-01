# The values of macOS, for tests/install/run.sh. The cases run inside the
# virtual machine that install/os/macos.sh states.
#
# A new macOS 26.6.2, from the template macos-26 of Lima, lacks the five
# requirements below. It holds libcurl 8.7.1 and openssl. The runs that
# install/os/macos.md records measured both facts.

SYS_MISSING="git, with which Lake fetches lean-aibackend
elan, with lake and lean on the PATH
a C compiler, as cc
python3 with the ssl module
the SDK path of the Command Line Tools for Xcode, through xcrun"

SYS_PLANS="install the Command Line Tools for Xcode, through softwareupdate under sudo
download the installer of elan"

. "$TESTS/systems/vm.sh"
