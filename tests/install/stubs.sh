# Stubs of the tools, for the tests of install.sh. The mock OS dependent
# installation scripts and the test runner source this file. A stub is a small
# script in $MOCK_BIN.
#
# The variables below select the behaviour of the stubs at run time.
#   MOCK_STATE         directory where the stub of lake records its calls
#   MOCK_BUILD         ok, curl, config, os or unknown
#   MOCK_TEST          ok or fail
#   MOCK_CURL_VERNUM   the output of `curl-config --vernum`
#   MOCK_CURL_NOTLS    when set, `curl-config --features` omits SSL

write_stub() {
  mkdir -p "$MOCK_BIN"
  cat > "$MOCK_BIN/$1"
  chmod +x "$MOCK_BIN/$1"
}

# Creates the stubs of the requirement $1.
mock_stub() {
  case $1 in
    git)
      write_stub git <<'EOF'
#!/bin/sh
echo "git version 0.0.0 (stub)"
EOF
      ;;
    elan)
      write_stub elan <<'EOF'
#!/bin/sh
echo "elan 0.0.0 (stub)"
EOF
      write_stub lean <<'EOF'
#!/bin/sh
echo "Lean (stub)"
EOF
      write_stub lake <<'EOF'
#!/bin/sh
echo "lake $*" >> "$MOCK_STATE/lake.calls"
case $1 in
  build)
    case ${MOCK_BUILD:-ok} in
      ok) echo "Build completed successfully (34 jobs)."; exit 0 ;;
      curl)
        echo "✖ [30/34] Building prove:exe (16ms)"
        echo "info: stderr:"
        echo "ld.lld: error: unable to find library -lcurl"
        echo "clang: error: linker command failed with exit code 1 (use -v to see invocation)"
        echo "Some required targets logged failures:"
        echo "- prove:exe"
        echo "- scenarios:exe"
        echo "error: build failed"
        exit 1 ;;
      config)
        echo "error: compiled configuration is invalid; run with '-R' to reconfigure"
        exit 1 ;;
      os)
        echo "error: MOCK-OS-ERROR the mock system refuses the build"
        exit 1 ;;
      *)
        echo "error: a failure that no diagnosis knows"
        exit 7 ;;
    esac ;;
  test)
    case ${MOCK_TEST:-ok} in
      ok) echo "scenario book: ok, 1 ms"; echo "all scenarios passed"; exit 0 ;;
      *) echo "FAIL book hk_art_40 does not pass the Lean check"; echo "scenario book: failed, 1 ms"; exit 1 ;;
    esac ;;
esac
EOF
      ;;
    cc)
      write_stub cc <<'EOF'
#!/bin/sh
echo "cc (stub)"
EOF
      ;;
    libcurl)
      write_stub curl-config <<'EOF'
#!/bin/sh
case $1 in
  --version) echo "libcurl 0.0.0 (stub)" ;;
  --features) echo "IPv6"; [ -n "${MOCK_CURL_NOTLS:-}" ] || echo "SSL" ;;
  --vernum) echo "${MOCK_CURL_VERNUM:-080701}" ;;
esac
EOF
      ;;
    python3)
      write_stub python3 <<'EOF'
#!/bin/sh
exit 0
EOF
      ;;
    openssl)
      write_stub openssl <<'EOF'
#!/bin/sh
echo "OpenSSL 0.0.0 (stub)"
EOF
      ;;
    mock_sdk)
      write_stub mock-sdk <<'EOF'
#!/bin/sh
exit 0
EOF
      ;;
    *) return 1 ;;
  esac
}
