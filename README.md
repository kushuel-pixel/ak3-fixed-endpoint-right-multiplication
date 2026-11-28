# AK(3) fixed-endpoint right-multiplication theorem

Lean 4 formalization accompanying the follow-up to 034.

**Theorem.** Let a finite sequence of the 14 allowed moves take the fixed ordered pair of words `S = (fWord, rWord)` to `(aWord, bWord)`. Count only the right multiplications, recording **A** when the first row changes and **B** when the second row changes. Either their sequence is exactly **ABABAB** or **BABABA**, or there are **at least eight** right multiplications. Inversions and conjugations may occur between them. There is no bound on intermediate word length or total move count. [Lean statement and axiom guard](proof/MoveForcingTerminal.lean)

This is a necessary condition for reaching the specified endpoint. Existence of an alternating six-multiplication path, a lower bound for paths from S to E₃, and general nonreachability are outside its scope. The endpoint equality is equality of ordered pairs of reduced words. For these endpoints it is equivalent to equality after evaluating the run in the free group. [Endpoint words](proof/AK3SSevenWords.lean) · [Lean check of the equivalence](proof/Review034.lean)

**日本語**　固定端点 S=(f,r) から (a,b) に到達する任意の有限操作列では、右乗法だけを出現順に読むと、両行交互にちょうど6回、または合計8回以上となる。途中語長と総手数に上限はない。交互6回の経路の実現、S→E₃ の下界、一般の不達は本定理の範囲外である。

## Read the proof

1. The definitions specify the 14 moves, their action on words, and how to extract the row schedule. [Move semantics](proof/Verify/AtomicSemantics.lean) · [Row schedules](proof/MoveForcingSynthesis.lean)
2. The proof combines the six-multiplication schedule catalogue with the exclusions of nonalternating schedules. The resulting lemma takes signed nonconjugacy as its input. [Catalogue](proof/SixCatalogue.lean) · [Combination lemma](proof/MoveForcingClose.lean)
3. The endpoint proof supplies signed nonconjugacy. The final theorem takes only the move list and the endpoint equation. Its transitive axiom audit permits `propext`, `Classical.choice`, and `Quot.sound`. [Endpoint input](proof/EndpointConclusion.lean) · [Final theorem](proof/MoveForcingTerminal.lean)

## Reproduce

On Windows, use `git clone -c core.longpaths=true https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication.git` to enable long paths for this checkout.

Use Git, elan, Python 3, and GNU Make in a POSIX shell. The repository pins Lean 4.35.0 and the mathlib revision. All 925 project modules needed by the theorem are plain Lean sources in [proof/](proof/). Run from the repository root.

```sh
python3 verify.py --sources-only
lake exe cache get
lake env python3 verify.py
```

The first command checks the bundled theorem sources against the digest of the reviewed build. The final command builds them in a fresh temporary directory, checks the word/group endpoint equivalence, and imports the theorem from another module to print its axioms. The expected final output is:

```text
'AK3.SSeven.Endpoint.SubSynthesis.fixed_endpoint_alternating_or_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

For a resumable build, use `lake env python3 verify.py --build-dir /tmp/ak3-034-build --jobs 2` with a dedicated directory. If you already have the matching project objects, `lake env python3 verify.py --objects /path/to/objects` rebuilds the final theorem and the two review checks.

## Verification record

The research clean build compiled the 925 theorem modules and an external import check using the pinned, prebuilt mathlib. The submission replay checked the bundled source digest, rebuilt the final theorem using those project objects, checked the endpoint equivalence, and audited the external import. [Clean build log](evidence/research-clean.log) · [Submission replay log](evidence/submission-import.log)

The source closure and clean build were fixed at research commit `0374a6b`. The reviewed scope and word/group equivalence were recorded at `d254eb3`. [Clean build and original archive provenance](https://github.com/kushuel-pixel/vesta-lean-verification/commit/0374a6bd84900334198abd82e2981f239e6fbcf6) · [Endpoint clarification](https://github.com/kushuel-pixel/vesta-lean-verification/commit/d254eb3975918e732f7967ff59650b738756a675)
