#!/usr/bin/env bash
# Verify (and optionally differential-test) the Verus verification crate.
#
# Usage:
#   ./verify.sh              # just verify
#   ./verify.sh --test       # verify, compile, and run the native differential tests
#
# Requires a built Verus checkout (see README.md). Override with VERUS_HOME.
set -euo pipefail
cd "$(dirname "$0")"

VERUS_HOME="${VERUS_HOME:-$HOME/research/verus}"
VERUS="$VERUS_HOME/source/target-verus/release/verus"
if [[ ! -x "$VERUS" ]]; then
    echo "error: verus binary not found at $VERUS" >&2
    echo "build it with: cd $VERUS_HOME/source && source ../tools/activate && vargo build --release" >&2
    exit 1
fi

if [[ "${1:-}" == "--test" ]]; then
    TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$VERUS_HOME/rust-toolchain.toml")
    "$VERUS" --compile --crate-type=lib --crate-name verus_miniz src/lib.rs --rlimit 60 -o libverus_miniz.rlib

    # Build the real miniz_oxide with the same rustc that Verus uses.
    MO_TARGET="${TMPDIR:-/tmp}/verus-miniz-diff-target"
    (cd ../miniz_oxide && rustup run "$TOOLCHAIN" cargo build --release --target-dir "$MO_TARGET")

    ADLER=$(ls "$MO_TARGET"/release/deps/libadler2-*.rlib | head -1)
    rustup run "$TOOLCHAIN" rustc --edition 2021 -C panic=abort tests_native/main.rs \
        --extern verus_miniz=libverus_miniz.rlib \
        --extern miniz_oxide="$MO_TARGET/release/libminiz_oxide.rlib" \
        --extern adler2="$ADLER" \
        -L dependency="$MO_TARGET/release/deps" \
        -L dependency="$VERUS_HOME/source/target-verus/release" \
        -o tests_native/diff_test
    ./tests_native/diff_test
else
    "$VERUS" --crate-type=lib src/lib.rs --rlimit 60
fi
