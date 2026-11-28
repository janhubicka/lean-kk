# Nonedge chronological assembly: unary phases, first split, and block reconstruction

## Mathematical argument and boundaries

The completed merged checkpoint remains the 1,607-report run of PR #518, with the independently verified enumeration of 24 accepted histories. The newer modules must pass their own exact-head build.

The earlier native-to-chronological transport can also be applied at a selected coding event: if k <= code(i), the event round is at most i, and 2i is live in its round. The exact ordinary prefix identifies the actual preOld pool. Thus equality of two old chronological columns is equivalent to equality of their native preOld columns.

At the earlier selected coding event the coded class is an actual singleton. A distinct later original must have a different complete old column. Choose the earliest position p where the two columns differ; it is strictly before that coding position. Its containing event is strictly before both selected coding events, so both targets are live. At the start of the block their old columns agree. A cover cannot split that class, by the strengthened exact class certificate. An unselected code cannot split it either, by its actual constant coding column. Hence the event is a private marker. Its length is one, so p is its starting position and the next boundary is p+1. The negative/positive orientation is read from the differing bits. No second first split exists, since the earliest differing position persists in all longer prefixes.

For the unary phases use a representative of the one occupied selected class. There is just one nonempty support on one sort. A strict projected cover has a forced positive singleton support and size 3 minus its lower capacity. Its capacity drops by one. A private marker either has zero selected column (neutral) or clips the single capacity at two. A strict marker clip is consequently exactly 3 to 2 and its size one is the same forced size formula. The actual final coding class is a singleton and saturation gives capacity one. Before the first split, transferring this unary calculation to both terminal names uses their equal-column pullback, not the false assertion that two duplicate labels form an injective restriction.

For reconstructing the complete retained ordinary graph, compare two increasing lists of retained vertex positions of the same length. Suppose their normalized block partitions, selected coding ranks and complete columns into the selected coding vertices agree. Equal positions give zero loops. Distinct positions in one event give a positive edge since the event block is an actual clique (a code block has just one member). For different events, orient the pair in chronological order. If the later event is auxiliary, the edge is zero by the birth geometry. If the later event is coding, it is one of the selected vertices; use the corresponding column equality. Reverse directions follow by symmetry. The existing exact one-gap finite compression then identifies the entire padded code including E and all negative atoms. No equality of the full ordinary graph tables is assumed at this stage.

Lastly a finite trace may stutter for arbitrarily many invisible events. Compress only events with a genuine machine label. A simple suffix induction proves acceptance if the actual state is initially the initial state, finally done, invisible steps preserve the state, and visible steps satisfy next. The proved measure bounds visible length, regardless of the number of invisible events.

## Adversarial checks and remaining work

- First separation is unique as a position, not a claim that later marker bits can never differ.
- The block comparison is on normalized occurrences, not global event IDs, and assumes the selected code ranks and columns agree. The missing argument is that the legal history determines these data; the lemma does not assume full graph equality.
- Before splitting one must duplicate a unary class by the existing canonical pullback. After the first code the surviving branch label must be remembered to reconstruct its columns. The finite history itself distinguishes codeLeft and codeRight.
- The actual chronological transition state/label function and all its step certificates are still to be assembled using these local lemmas. The stuttering-trace lemma is an assembly tool, not a proof that the actual trace already meets those hypotheses.
- The exact BRD upper bound still needs the common-source Ramsey transfer for the realized histories, and the lower unavoidability proof is independent. No numerical re-enumeration is necessary.
- This batch is prepared as a single detached commit while the preceding CI runs. No validation promotion or claim of a completed parser is warranted.

## Exact-head implementation repair

The focused CI job for 5019c79 compiled both IntegerAgeCoverRestriction and NonedgeDiaryBlock. It stopped at the misplaced scoped option (after a declaration docstring) and the dependent cover-projection `change` with an open disjunction metavariable, which exhausted two million heartbeats. This batch removes the misplaced scoped options, uses typed pre/post results and a closed disjunction, and rewrites the small pool equality before applying the native projection. The descriptor uses the same explicit intermediate results. The preceding verified merged checkpoint remains unchanged.
