# Independent triples: exact recurrence and efficient cover enumeration

This is a separate preparation branch based on 9b05009 (PR #519).
No pull request is opened, no root import is changed and no new CI run is
requested while the final nonedge kernel check is active.

## Actual independently reproduced computation

The script scripts/independent_small_count.py was run locally. It enumerates
all raw maps into {1,2,3} on the nonempty supports of at most three ordered
sorts, and canonicalizes using every normalized integer clique vector with
total weight at most three. It then counts genuine Hasse covers, ordered
splits and controlled zero-passing codes, without quotienting by
permutations. Its optimized Hasse predecessors agree with an exhaustive
search of all strictly smaller canonical profiles for every profile.

    width 1: 3 ages, 2 covers, 1 labelled code transitions
    width 2: 13 ages, 18 covers, 6 labelled code transitions
    width 3: 103 ages, 242 covers, 39 labelled code transitions
    independent 1: 1
    independent 2: 24
      split subtotals (3,2,1): (16, 6, 2)
    independent 3: 120487
      split subtotals (3,2,1): (119147, 1324, 16)
    PASS: 112 evaluated recurrence states

These reproduce the manuscript's Proposition prop:independent-triple-count.
In particular the 39 coding transitions are labelled (profile, coordinate)
pairs, not 39 distinct profiles: only 31 profiles at width three admit
at least one code. The full mixed triple erasure equation is tested, not
just the singleton and pair conditions. The counts are for histories,
not a proof of ordinary graph BRDs. The expected numeric answers are only
regression assertions after the recurrence, not parameters.

## Exact cover optimization: English proof before candidate Lean

Given a positive genuine age F and a support S with F(S)>1, clip F(S)
to F(S)-1 and canonicalize, obtaining Q_S. The constant-one age witnesses
positivity of the clipped constraint system. The canonicalizer is below
the raw clip and hence below F, strictly at S. For every genuine age
G<F, choose a support at which G(S)<F(S); positivity ensures F(S)>1
and G is below the corresponding raw clip. Greatestness gives G<=Q_S.

Consequently, every Hasse predecessor equals at least one Q_S: it is
below such a Q_S, which is itself strictly below F. Conversely, if Q_S
is maximal among the distinct clips, then an intermediate genuine age H
with Q_S<=H<F is below some Q_T, so maximality gives Q_S=Q_T and H=Q_S.
Deduplication matters for cover targets: two changed supports may give
the same canonical profile. Split and code transitions instead retain
their separate coordinate labels even when their resulting states agree.

Kk/IndependentSmallCoverSearch.lean contains candidate proofs of this
general width-independent reduction for K4-free ages; its local focused
axiom audit is provided. These Lean proofs have not been built yet.
This makes a kernel-friendly finite recurrence possible without
quadratic search over all 2187 raw profiles at every state.

## Next validation milestones

1. Represent width <=3 positive normalized ages in a finite computable
   type, and prove the actual full-support and multiplicity dictionary.
   Use the one-unit clip theorem instead of testing arbitrary intermediate
   ages computationally.
2. Count accepted histories by their exact labelled first-step recurrence,
   proving soundness, completeness and the well-founded measure on
   (remaining splits, width, sum of capacities). Check a compact dynamic
   programming certificate instead of materializing 120487 full words
   or relying on native_decide. Validate the three split subtotals.
3. Generalize the checked lower compatible-cover construction (already
   parameterized by width) and independent code construction (already
   parameterized by the number of survivors). The new mathematical
   obligation is the arbitrary-position split with all other sorts held
   compatible, then the deterministic three-terminal chronological reader.
   It must keep previously selected independent coding vertices zero and
   preserve true target lexicographic order. Do not merely reuse the
   two-sort split formula without its general mixed-support proof.
4. Generalize the actual retained upper source/palette comparison from
   one split/two terminal codes to the three-terminal phase structure.
   Only after the infinite lower and upper transfers can the exact
   ordinary triple BRD be claimed.

No manuscript edits, nonedge branch changes, or verified-Lean claims are
made here. The nonedge result remains gated by its own exact-head build.
