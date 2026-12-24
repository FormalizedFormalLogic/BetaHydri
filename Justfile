default:
    @just --list

cache:
    lake exe cache get --lake-cache
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/Foundation --package Foundation \
      || echo "cache miss: Foundation"
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/AlphaCentauri --package AlphaCentauri \
      || echo "cache miss: AlphaCentauri"
    LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
      --repo FormalizedFormalLogic/BetaHydri \
      || echo "cache miss: BetaHydri"

build: cache
    lake build

axiom-audit:
    lake exe forgive BetaHydri

no-sorry:
    #!/usr/bin/env bash
    set -euo pipefail
    if grep -rnE '\bsorry' --include='*.lean' BetaHydri.lean BetaHydri; then
        echo >&2 "no-sorry: 'sorry' is not allowed; declare the unproved statement as an 'axiom'"
        echo >&2 "no-sorry: under the name its theorem will keep and list it in forgive.yml"
        exit 1
    fi
    if ! command -v yq >/dev/null 2>&1; then
        echo >&2 "no-sorry: yq is required to check forgive.yml (https://github.com/mikefarah/yq)"
        exit 1
    fi
    if [ "$(yq '[.. | select(. == "sorryAx")] | length' forgive.yml)" != 0 ]; then
        echo >&2 "no-sorry: forgive.yml forgives 'sorryAx'; forgive the axiom's own name instead"
        exit 1
    fi
    echo "no-sorry: ok"

check-pr-title title:
    #!/usr/bin/env bash
    set -euo pipefail
    script=$(curl -fsSL https://raw.githubusercontent.com/FormalizedFormalLogic/automation/main/scripts/check-pr-title.py)
    PR_TITLE={{ quote(title) }} python3 -c "$script"

# The library states no open problem yet; drop `--allow-empty` with the first one.
open-problems:
    lake exe open_problems BetaHydri --repository FormalizedFormalLogic/BetaHydri \
      --output pages/open-problems/open-problems.json --allow-empty

import-graph:
    lake exe graph --to BetaHydri import_graph.png import_graph.pdf import_graph.html

mk-all:
    lake exe mk_all --lib BetaHydri --module
