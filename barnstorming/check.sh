#!/bin/sh
# Builds the theorem from your own cartridge dump and compares its statement and axioms with what this folder claims.
# Needs a C compiler (cc, or set CC) for the contact tables. Times and memory: README.md.
# All old results about the ROM are deleted first, so a pass is always a new one.
# WARNING: afterwards .lake/ contains the bytes of your ROM, and local/ tables made from it. Do not share these folders.
cd "$(dirname "$0")" || exit 1
command -v lake >/dev/null 2>&1 || { echo "lake not found: install elan, which brings the right Lean (https://github.com/leanprover/elan, see README.md)"; exit 1; }
want=372663097b419ced64f44ef743fe8d0af4317f46
tables=76111172eba19b3a2d5f8ac827b74776939e5222
[ -f rom/barnstorming.a26 ] || { echo "no ROM: put your own dump at rom/barnstorming.a26 (see rom/README.md)"; exit 1; }
have=$(sha1sum < rom/barnstorming.a26 | cut -c1-40)
[ "$have" = "$want" ] || { echo "wrong ROM: SHA-1 is $have, expected $want"; exit 1; }
mkdir -p local .lake
${CC:-cc} -O2 -w -o local/maketables tools/tables/maketables.c && local/maketables rom/barnstorming.a26 local/tables.bin || exit 1
have=$(sha1sum < local/tables.bin | cut -c1-40)
[ "$have" = "$tables" ] || { echo "the contact tables differ from ours: SHA-1 is $have, expected $tables"; exit 1; }
echo "contact tables: as ours"
rm -rf .lake/build/lib/lean/Cart .lake/build/lib/lean/Cart.* .lake/build/lib/lean/Statement.*
lake build Statement || exit 1
lake env lean checks/Report.lean > .lake/Report.txt || { cat .lake/Report.txt; exit 1; }
if diff checks/Report.expected .lake/Report.txt; then echo "OK: Report is as published"
else echo "DIFFERENT from checks/Report.expected"; exit 1; fi
