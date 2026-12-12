#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') asset=chrono-host-bootstrap-linux-x86_64 ;;
    'Darwin arm64') asset=chrono-host-bootstrap-macos-aarch64 ;;
    *) echo 'Unsupported runner platform' >&2; exit 1 ;;
esac
case $0 in */*) dir=${0%/*} ;; *) dir=. ;; esac
CHRONO_PUBLIC_SH_ENTRY=$0 exec "$dir/seeds/$asset" ci-install-tools-v1 \
    chrono-harness=CHRONO_CI_HARNESS_EXECUTABLE \
    chrono-worktree=CHRONO_CI_WORKTREE_EXECUTABLE \
    chrono-diagnostics=CHRONO_CI_DIAGNOSTICS_EXECUTABLE \
    chrono-ci=CHRONO_CI_EXECUTABLE \
    chrono-judge-ci=CHRONO_CI_JUDGE_CI_EXECUTABLE \
    chrono-judge-routes=CHRONO_CI_JUDGE_ROUTES_EXECUTABLE \
    chrono-judge-registration=CHRONO_CI_JUDGE_REGISTRATION_EXECUTABLE \
    chrono-judge-projects=CHRONO_CI_JUDGE_PROJECTS_EXECUTABLE \
    chrono-judge-filemap=CHRONO_CI_JUDGE_FILEMAP_EXECUTABLE \
    chrono-host-bootstrap=CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE \
    verus \
    chrono-inputs \
    chrono-judge-cost \
    chrono-judge-mixed \
    chrono-judge-workflow
