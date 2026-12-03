# The cases of install.sh. Every system runs the same cases. A case holds no
# detail of a system. It names a state of the system, the faults of a run and
# the expected facts. The bindings of the system give them a meaning.
#
# The mock system binds a case to stubs, in tests/install/mock_harness.sh. A
# real system binds it to real tasks inside its virtual machine, in
# tests/install/real_harness.sh, with the values and the tasks of that system
# in tests/install/systems.
#
# A case has this form.
#   if begin "<name>" <state> [<feature> ...]; then ... fi
# The states are ready, new, bare and but_one. A system that lacks a feature
# reports the case as not applicable, with the reason.
#
# The bindings define the functions below.
#   run [<fault> ...]         runs install.sh with INPUT, ARGS and OS_NAME
#   expect_build <stages>     both, only or none
#   expect_installed <what>   missing, none or one requirement
#   expect_removed <what>     missing or none
#   expect_state <state>      ready or new
#   expect_record <content>   none or the content of the record
#   expect_vm <fact>          a fact about the virtual machine

if begin "a ready environment builds and tests without a question" ready; then
  run
  expect_code 0
  expect_no_out "Install these tools now"
  expect_out "The package is built and its tests pass"
  expect_build both
fi

if begin "missing tools, answer yes" new; then
  INPUT="y
"
  run
  expect_code 0
  expect_each expect_out "$SYS_MISSING" "missing  "
  expect_each expect_out "$SYS_PLANS" "plan: "
  expect_out "Install these tools now"
  expect_installed missing
  expect_build both
fi

if begin "missing tools, answer no" new; then
  INPUT="n
"
  run
  expect_code 2
  expect_out "Cancelled"
  expect_installed none
  expect_build none
fi

if begin "missing tools, no answer" new; then
  run
  expect_code 2
  expect_build none
fi

if begin "missing tools, option --yes" bare; then
  ARGS=--yes
  run
  expect_code 0
  expect_no_out "Install these tools now"
  expect_build both
fi

if begin "an installation fails" new install_fail; then
  ARGS=--yes
  run install_fail
  expect_code 1
  expect_out "the installation of $SYS_FAIL reported a failure"
  expect_out "The environment is still not ready"
  expect_build none
fi

if begin "option --check on a ready environment" ready; then
  ARGS=--check
  run
  expect_code 0
  expect_out "The environment is ready"
  expect_build none
fi

if begin "option --check with a missing tool" but_one; then
  ARGS=--check
  run
  expect_code 1
  expect_out "missing  $SYS_ONE_TITLE"
  expect_no_out "Install these tools now"
  expect_installed none
fi

if begin "a libcurl below 7.85.0" ready curl_old; then
  ARGS=--check
  run curl_old
  expect_code 1
  expect_out "libcurl has the version number 075100, below 075500"
fi

if begin "a libcurl without TLS support" ready curl_notls; then
  ARGS=--check
  run curl_notls
  expect_code 1
  expect_out "a libcurl without TLS support"
fi

if begin "a further requirement of the system" ready extra_requirement; then
  INPUT="y
"
  run extra_requirement
  expect_code 0
  expect_out "missing  $SYS_EXTRA_TITLE"
  expect_installed "$SYS_EXTRA_ID"
  expect_build both
fi

if begin "the build fails at the link step" ready build_link; then
  run build_link
  expect_code 3
  expect_out "Build report"
  expect_out "Targets  .*prove"
  expect_out "The linker did not find the library libcurl"
  expect_out "Action\\. Install the development files of libcurl"
  expect_out "Full log"
  expect_build only
fi

if begin "the build fails with an invalid configuration" ready build_config; then
  run build_config
  expect_code 3
  expect_out "The compiled configuration of Lake is invalid"
  expect_out "lake -R build prove scenarios"
fi

if begin "the build fails with a cause of the system" ready build_os; then
  run build_os
  expect_code 3
  expect_out "$SYS_OS_DIAGNOSIS"
  expect_no_out "No known cause"
fi

if begin "the build fails with an unknown cause" ready build_unknown; then
  run build_unknown
  expect_code 3
  expect_out "with the exit code"
  expect_out "No known cause matches the log"
  expect_build only
fi

if begin "the tests fail" ready test_fail; then
  run test_fail
  expect_code 4
  expect_out "Test report"
  expect_out "$SYS_TEST_FAIL_TEXT"
  expect_build both
fi

if begin "a system without an OS dependent installation script, ready" ready; then
  OS_NAME=nosuchsystem
  run
  expect_code 0
  expect_out "No OS dependent installation script exists for this system"
  expect_build both
fi

if begin "a system without an OS dependent installation script, with a missing tool" new; then
  OS_NAME=nosuchsystem
  ARGS=--yes
  run
  expect_code 1
  expect_out "this script cannot install a tool here"
  expect_build none
fi

if begin "an OS dependent installation script that installs nothing" ready incomplete_script; then
  OS_NAME=$SYS_INCOMPLETE
  ARGS=--yes
  run
  expect_code 1
  expect_out "missing  $SYS_EXTRA_TITLE"
  expect_out "installs no tool"
  expect_build none
fi

if begin "an unknown option" ready; then
  ARGS=--frobnicate
  run
  expect_code 64
  expect_build none
fi

if begin "the option --os selects the system" ready other_script; then
  OS_NAME=nosuchsystem
  ARGS="--os $SYS_OTHER_SCRIPT --check"
  run
  expect_out "Environment of the system '$SYS_OTHER_SCRIPT'"
fi

# The cases of the option --uninstall.

if begin "the removal takes the installed tools and no other" new; then
  ARGS=--yes
  run
  expect_code 0
  ARGS="--uninstall --yes"
  run
  expect_code 0
  expect_out "plan: $SYS_UNINSTALL_PLAN"
  expect_removed missing
  expect_out "missing  elan"
  expect_state new
  expect_record none
fi

if begin "the removal on a system where the script installed nothing" ready; then
  ARGS="--uninstall --yes"
  run
  expect_code 0
  expect_out "installed no tool here"
  expect_removed none
  expect_state ready
fi

if begin "the removal, answer no" new; then
  ARGS=--yes
  run
  ARGS=--uninstall
  INPUT="n
"
  run
  expect_code 2
  expect_out "Remove these tools now"
  expect_out "The script removed nothing"
  expect_removed none
fi

if begin "a removal that fails keeps the tool on record" new uninstall_fail; then
  ARGS=--yes
  run
  ARGS="--uninstall --yes"
  run uninstall_fail
  expect_code 1
  expect_out "The removal is not complete. These tools remain. $SYS_FAIL"
  expect_record "$SYS_FAIL"
fi

if begin "the removal on a system whose OS dependent installation script removes nothing" new incomplete_script; then
  ARGS=--yes
  run
  OS_NAME=$SYS_INCOMPLETE
  ARGS="--uninstall --yes"
  run
  expect_code 1
  expect_out "removes no tool"
fi

# The cases of the option --vm. They come last, since a real system creates
# and deletes its virtual machine in them.

if begin "a virtual machine runs the script" ready; then
  VM_FRESH=1
  ARGS=--vm
  run
  expect_code 0
  expect_out "image    $SYS_IMAGE"
  expect_out "The package is built and its tests pass"
  expect_out "ended with the exit code 0"
  expect_vm created
  expect_vm source
  expect_vm ran
  expect_vm kept
  expect_out "ok       $SYS_PROVIDER_TITLE"
  expect_out "$SYS_VM_CONFIG"
  expect_build both
fi

if begin "a virtual machine, deleted at the end" ready; then
  ARGS="--vm --vm-delete"
  run
  expect_code 0
  expect_vm deleted
  expect_out "is deleted"
fi

if begin "a virtual machine, without the installed tools and shut down at the end" new; then
  ARGS="--vm --yes --vm-reset"
  run
  expect_code 0
  expect_installed missing
  expect_removed missing
  expect_vm uninstall_ran
  expect_vm stopped
  expect_vm kept
  expect_out "holds no tool of the script any more"
  expect_out "is shut down"
  expect_state new
fi

if begin "a virtual machine whose shutdown fails" ready vm_stop_fail; then
  ARGS="--vm --vm-reset"
  run vm_stop_fail
  expect_code 0
  expect_out "could not shut the virtual machine"
fi

if begin "a virtual machine with missing tools, answer yes" new; then
  ARGS=--vm
  INPUT="y
"
  run
  expect_code 0
  expect_out "Install these tools now"
  expect_installed missing
fi

if begin "a virtual machine passes the options --check and --yes on" new; then
  ARGS="--vm --check --yes"
  run
  expect_code 1
  expect_vm ran_check
  expect_build none
fi

if begin "a virtual machine returns the exit code of a failed build" ready build_any; then
  ARGS=--vm
  run build_any
  expect_code 3
  expect_out "Build report"
  expect_out "ended with the exit code 3"
fi

if begin "an existing virtual machine, reused" ready; then
  ARGS=--vm
  run
  ARGS="--vm --vm-reuse"
  run
  expect_code 0
  expect_out "The virtual machine exists, so this run uses it"
  expect_vm started
  expect_vm created_once
fi

if begin "the option --vm-reuse without a machine creates one" ready; then
  VM_FRESH=1
  ARGS="--vm --vm-reuse"
  run
  expect_code 0
  expect_vm created
fi

if begin "a provider that is not ready, installed by the host" ready provider_unready; then
  ARGS="--vm --yes"
  run vm_unavailable
  expect_code 0
  expect_out "missing  $SYS_PROVIDER_TITLE"
  expect_out "plan: $SYS_PROVIDER_PLAN"
  expect_installed "$SYS_PROVIDER"
  expect_vm created
  expect_build both
fi

if begin "a provider that is not ready, answer no" ready provider_unready; then
  ARGS=--vm
  INPUT="n
"
  run vm_unavailable
  expect_code 2
  expect_out "created no virtual machine"
  expect_installed none
  expect_vm not_created
fi

if begin "a provider that is not ready, with the option --check" ready provider_unready; then
  ARGS="--vm --check"
  run vm_unavailable
  expect_code 1
  expect_installed none
  expect_vm not_created
fi

if begin "a provider whose installation fails" ready provider_unready; then
  ARGS="--vm --yes"
  run vm_unavailable provider_install_fail
  expect_code 1
  expect_out "The provider '$SYS_PROVIDER' is still not ready"
  expect_vm not_created
fi

if begin "a provider that is not ready, on a host that installs nothing" ready provider_unready incomplete_script; then
  OS_NAME=$SYS_INCOMPLETE
  ARGS="--vm --os $SYS_NAME --yes"
  run vm_unavailable
  expect_code 1
  expect_out "has no OS dependent installation script that installs the provider"
  expect_vm not_created
fi

if begin "a virtual machine of a system other than the host" ready other_host; then
  OS_NAME=$SYS_HOST_SCRIPT
  ARGS="--vm --os $SYS_NAME"
  run
  expect_code 0
  expect_out "Virtual machine of the system '$SYS_NAME'"
  expect_out "Test environment of the host '$SYS_HOST'"
  expect_vm ran
  expect_build both
fi

if begin "a provider that fails to create the machine" ready vm_create_fail; then
  VM_FRESH=1
  ARGS=--vm
  run vm_create_fail
  expect_code 1
  expect_out "could not create the virtual machine"
  expect_build none
fi

if begin "an unknown provider" ready; then
  ARGS=--vm
  run unknown_provider
  expect_code 1
  expect_out "No provider of virtual machines has the name 'nosuchprovider'"
fi

if begin "a system whose OS dependent installation script states no virtual machine" ready incomplete_script; then
  OS_NAME=$SYS_INCOMPLETE
  ARGS=--vm
  run
  expect_code 1
  expect_out "states no virtual machine for the provider '$SYS_PROVIDER'"
fi

if begin "a system whose OS dependent installation script knows another provider only" ready other_provider; then
  ARGS=--vm
  run other_provider
  expect_code 1
  expect_out "states no virtual machine for the provider 'other'"
fi
