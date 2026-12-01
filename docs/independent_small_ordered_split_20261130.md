# Ordered compatible splits: exact endpoint and chronological realization

## Verified predecessor and remaining compiler issue

Root CI 46404249336 at 981b98f compiled IndependentSmallMachine,
IndependentSmallCertificate (including the unconditional finite history
cardinalities 1, 24 and 120487), IndependentSmallCoverSearch,
IndependentSmallPrivateSplit, IndependentSmallCompatibleSplit and
IndependentSmallSplitChronology. All fourteen certificate chunks and their
assembly passed. In particular the full arbitrary-width physical split
age and the two chronological neutral intervals now compile. This is
kernel compilation of those modules, not yet a completed central axiom
audit or the triple BRD theorem. The sole reported source failure is
capacity_map_masks, blocking the remaining transition dictionary.

The new indexing proof uses the actual pinned Lean v4.35.0-rc3 library
lemmas List.getElem?_map and List.getElem?_range. For a mask i+1 in
the positive mask range, the defining optional index is i and is in
range. Applying these lemmas twice yields some (f (i+1)), then getD
returns that value. This removes the redundant finite tactic cascade
entirely, and works at any width. No numerical row changes.

## Orientation of the actual split

Let pi be the ordered parent map duplicating the one parent into
adjacent daughters a<b. Distinct parents are already ordered in the
old target front. From the now compiled compatible split endpoint
construct actual source and target refinements, using b as the privately
refined daughter. The endpoint ages are the pullback of the old source
age capped at singleton b by two.

If the actual target lex order of a,b is correct, no relabeling is
needed. Otherwise use the transposition tau swapping a,b on both
source and target families. In the reverse case the unchanged daughter
a cannot have rank two: a rank-two type has no old positive bit and
cannot be lexicographically later than any type. Thus the split parent
has rank at most one (zero based). Its capacity is at most two.

The whole pulled-back age is then invariant under tau. Indeed the
singleton cap is redundant, since the parent capacity is at most two.
The identity pi(tau(i))=pi(i) means the image of every support under
pi after tau is exactly its original image under pi. The full physical
readout pullback theorem, already compiled, proves the equality for
the reindexed source and target ages. No assumption of raw=canonical
mixed bounds or of source lex ordering is needed.

Both source and target families are reindexed together, preserving
injectivity, extensions of the correct old parents, equality of ranks
and actual rank-large fibres. The other relative orders persist:
if old parent i precedes old parent j, the old first differing bit
continues to distinguish any extensions. The only pair of labels
with equal parents is the oriented daughters. Thus the new target
front is genuinely sorted.

The previously compiled chronological split theorem now applies
using the section sigma selecting a and all other parents. Its
hypotheses are furnished by the oriented compatible endpoint; the
target endpoint age uses the equality of old source and target ages.
It returns the real first target disagreement s and the two full
age-neutral intervals before and after s. In particular the new
proof does not assume the absence of hidden events.

## Boundary

The new source is a candidate until CI. The finite cardinality is
already compiled at the predecessor, but its exact all-support
transition correspondence and the integrated strict axiom gate remain
pending. The orientation theorem and its composition with chronology
are for arbitrary ordered finite fronts, with explicit collapse and
section hypotheses. The small-width instantiation, complete
independent-history induction, previous-code bookkeeping, and sharp
upper transfer remain separate work. The merged nonedge theorem is
unchanged. No manuscript marker is promoted.
