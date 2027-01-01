default:
    @just --list

cache:
    lake exe cache get --lake-cache || lake exe cache get --lake-cache=false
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

# The library states no open problem yet; drop `--allow-empty` with the first one.
open-problems:
    lake exe open_problems BetaHydri --repository FormalizedFormalLogic/BetaHydri \
      --output pages/open-problems/open-problems.json --allow-empty

import-graph:
    lake exe graph --to BetaHydri import_graph.png import_graph.pdf import_graph.html

mk-all:
    lake exe mk_all --lib BetaHydri --module
