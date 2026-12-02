# Native independent upper-bound transition audit

## Verified starting point

PR #521 passed all 15 workflows at a2e5a7ce8d260c370b414a24d84cc5bbb3774116;
the full build and strict 2070-report transitive axiom audit passed
(https://github.com/janhubicka/lean-kk/actions/runs/46761682738).
Merged main: 3bc3149d01784cea9bd89b0a9b6c4eafaf052387.
The theorem `Kk.IndependentSmall.independentTriple_lower` gives the
actual copy-degree lower bound 120487 in any ordinary Henson 4 graph.
`independentTriple_upper_of_source_history` is verified but conditional.

## New local transition proofs

For an actual native coding event the entire old age is saturated by
actual future cliques, and the coded class is a singleton. Let U be
any occupied nonempty union of surviving sorts with no adjacency to
the coded original r, and T = U union {sort r}. A clique supported in
T that contains r contains no other vertex. It has size at most one,
which is at most the attained capacity of U. Every other clique
supported in T lies in U. Conversely U is a sub-support of T. Thus
the actual maxima, and hence the old capacities, are identical.
This proves the full erasure criterion, including the triple support,
rather than inferring it from pairwise erasure. Column constancy
transports nonadjacency of selected representatives to every actual
vertex in their sorts. Apply the existing survivor neutrality theorem
to obtain exactly the deletion table.

A marker on an already separated tuple is positive on at most one
coordinate: two positive vertices must have had identical old
columns. When all columns are zero the age is unchanged. Otherwise
the old age is clipped at the selected singleton by the bound two.
The existing canonical singleton-cap lemma gives the clipped function
itself, with no change of any mixed support. If strict, the singleton
capacity was three and now is two, so no age lies strictly between
the two functions. The unique minimal changed support, block length
and all selected bits are determined by these endpoints. Together
with the already proved cover descriptor this treats every strict
auxiliary event on a fixed separated front.

At a genuine ordered split, equality of all old columns with their
parent representatives gives the full pullback graph age (including
duplicated sorts). The marker's single positive daughter imposes
exactly its singleton cap at two. The verified split dictionary
identifies this with the exact successor table. The code, split and
cover introduction lemmas connect these mathematical operations to
the machine's actual outgoing edge set.

## From actual cuts to an accepted history

For a fixed triple, label its three vertices in coding order. At each cut,
map each uncoded label to its occupied branch. Two live labels share a
branch exactly when their old columns agree. The finite state consists
of the ordered branch count, the number of uncoded labels minus this
count, and the complete age on one representative per branch.

A quiet event keeps the same front. A strict cover keeps that front and
records the minimal changed support, the block length and the bit on
each live label. At a split, the positive and negative daughters are
both occupied. Their labels determine their parent, and the positive bit
distinguishes the daughters. A selected code removes the branch of the
vertex actually coded. Restriction along the order embedding that skips
this branch preserves the order of every survivor.

The empty initial pool gives state `initial 3`. Immediately after the
last selected code the active set is empty. Induction over these cuts
gives `Kk.NativeIndependentTuple.exists_native_history`. Its conclusion
includes a trace witnessing how the actual events produce the accepted
history. The proof and its transitive axioms are checked by the central
and small-independent verification scripts.

## Remaining upper-bound obligation

The trace contains the actual event positions and terminal labels. The
numeric history stores the machine steps and their successor states.
To apply `independentTriple_upper_of_source_history`, prove that two
triples with equal numeric histories have the same three complete
retained source prefixes in chronological order. The existing
`sourceCode_eq_of_word` reduces this comparison to a common retained
block word, including its endpoint at each selected code.
