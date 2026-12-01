# Certificate assembly repair and compatible splits with other live sorts

## Verification of the predecessor

The exact-head root run 46372969129 at 4b130d8 compiled
IndependentSmallMachine and IndependentSmallCoverSearch. All fourteen
independently checked certificate chunks elaborated, including their
Boolean row tests of closure, strict measure decrease and exact sums.
The only error in IndependentSmallCertificate was an rcases tactic in
the assembly of the chunks: simplification exposed the entries of the
last chunk instead of preserving its membership predicate. Replace
the large disjunction by a general lemma for concatenating two lists
of good rows and apply it repeatedly. No row or computed count changes.

The support/weight dictionary reported one indexing proof failure.
Supply the explicit uniform bound i<7 first, then case-split the
small index and width, avoiding interval_cases on an impossible
dependent bound. The private split algebra had three local failures:
an ambiguous min inequality, an already-closed goal, and an
unfolded singleton capacity whose equality to three was not used.
Repair these without changing any mathematical statements.

## General compatible split construction

We now work with any map pi from new to old labels which is injective
away from one distinguished new label b. The intended application
has exactly one other preimage of pi(b), namely the negative daughter.
The old source front is a genuine common-level injective family with
compatible rank-large target fibres.

Choose one private extension z of u(pi(b)) with a genuinely different
old-neighbour set, rank min(old rank,1), and a compatible target
checkpoint t. At ranks zero and one use the verified isolated
same-rank daughter and largeness under same-rank cone restriction.
At rank two use the verified compatible unit-drop theorem;
different rank forces different neighbourhoods.

Make the new source front w by using z at b and zero-padding every
other old parent to z.level. Use t at b in the preliminary target
family, retaining every other old target checkpoint. The preliminary
target levels are allowed to differ: the existing simultaneous
synchronization theorem is exactly formulated for that situation.

Each source child extends its parent. Equal new source types would
have equal old source prefixes, forcing equal parent labels by
injectivity of the old front. If both labels differ from b, the
injectivity of pi off b forces equality. If one equals b and the
other does not, their neighbourhoods differ by construction.
Thus the new source front is injective. Singleton ranks and
rank-large fibre conditions hold branchwise.

The new arbitrary-width private split age theorem identifies the
entire canonical age of the new source front with the pullback of
the old age clipped at the singleton of b. Synchronization gives
true source and target fronts of common levels, matching ranks,
large fibres, injectivity and the exact same full split age in both.
Both front families extend their old parent checkpoints.

This is the compatible endpoint construction. It is deliberately
stated for general sort maps, avoiding duplication of a separate
proof for each of the two possible split positions at width two.
The remaining chronological step must orient the daughters by
their actual target first difference and verify no hidden age
changes. In particular the maximal-rank branch cannot be the
lexicographically positive daughter; at lower ranks swapping the
two daughter labels must preserve the complete split age. The
other active branches keep their relative order by old-prefix
separation. This endpoint module does not yet claim that geometry.

## Scope

All new Lean proofs await CI. The finite computation has passed all
individual row checks, but the exact cardinality theorem still needs
the successful assembled certificate and strict axiom audit. The
general triple BRD and manuscript marker remain open. The verified
nonedge result is unchanged. All fifteen predecessor workflows
completed before the single branch update.
