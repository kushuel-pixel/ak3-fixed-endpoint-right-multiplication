"""Read a prepared third-orbit input in a smaller chain projection."""

import argparse
from pathlib import Path
from shutil import copyfile

import numpy as np

from check_cubic_eleven_third import paths_for
from check_cubic_mixed_triples import check
from check_cubic_nine_root_full import path_codes


def project_inputs(source, target, source_chains, target_chains, singleton_order):
    check(sorted(singleton_order) == list(range(8)), "expected a permutation of singleton labels 0 through 7")
    check(source.resolve() != target.resolve(), "different source and target directories")
    labels = np.array([*singleton_order, 8], dtype=np.int8)
    _, source_words = paths_for(source_chains)
    _, target_words = paths_for(target_chains)
    source_codes = path_codes(source_words)
    target_codes = path_codes(labels[target_words])
    positions = np.searchsorted(source_codes, target_codes)
    check(np.all(positions < len(source_codes)), "target paths must belong to the source projection")
    check(np.array_equal(source_codes[positions], target_codes), "target paths must belong to the source projection")

    source_weights = np.fromfile(source / "forward.bin", dtype="<u4")
    check(len(source_weights) == len(source_words), "wrong number of source coefficients")
    weights = source_weights[positions]
    reverse = np.argsort(path_codes(target_words[:, ::-1]))
    target.mkdir(parents=True, exist_ok=True)
    copyfile(source / "zech.bin", target / "zech.bin")
    weights.tofile(target / "forward.bin")
    weights[reverse].tofile(target / "reverse.bin")
    for length, name in ((4, "quartics.bin"), (5, "quintics.bin")):
        values = np.fromfile(source / name, dtype="<u4").reshape((9,) * length)
        values[np.ix_(*([labels] * length))].tofile(target / name)
    return positions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("target", type=Path)
    parser.add_argument("--source-chains", type=int, nargs="+", required=True)
    parser.add_argument("--chains", type=int, nargs="+", required=True)
    parser.add_argument("--singleton-order", type=int, nargs=8, default=tuple(range(8)),
                        help="source labels in target order")
    args = parser.parse_args()
    positions = project_inputs(args.source, args.target, args.source_chains, args.chains, args.singleton_order)
    print("projected paths:", len(positions))


if __name__ == "__main__":
    main()
