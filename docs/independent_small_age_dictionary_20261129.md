# Semantic dictionary for the independent-small finite machine

## Exact predecessor check

The root run 46299687035 at 3eb9afa successfully built
IndependentSmallCoverSearch, including the width-independent maximal-clip
Hasse characterization. The only reported source error was failure to
synthesize the decision procedure for the entire RowGood proposition in
IndependentSmallMachine. The other machine declarations elaborated.
IndependentSmallCertificate was not built because its import failed.

A bounded universal quantifier over the literal computable outgoing
list has the standard computable list decision procedure, just as the
already compiled Legal predicate does. Replace only the RowGood closure
quantifier by that list quantifier. Membership in the outgoing finset
is equivalent to membership in that same list, so the two proof uses
transfer by the toFinset membership equivalence. The mathematical
history language and distinct-edge sum recurrence are unchanged.

## English proof of the dictionary (before Lean)

Encode a nonempty support as the binary mask given by the sum of
2^i over its labels, and a normalized vector as the base-four
integer given by the sum of 4^i times its coordinate. For each d<=3
the support masks are bijective with the list of all positive masks
1,...,2^d-1. The image of the normalized weight type is exactly the
computational weight list; at each support the computed mass agrees
with the true finite sum. These three small finite tests are exhaustive
at the four widths, not tests of random selected profiles.

Given any raw capacity list p, read it on a real support by evaluating
its mask. An encoded weight is in the computational feasible list iff
it respects every actual support inequality. The forward implication
uses the mask membership of each actual support. The reverse uses mask
surjectivity to check every computed inequality. Every feasible
computational weight has an actual normalized preimage by image
surjectivity. Thus the literal list of support masses has the same
maximum as the mathematical finite supremum defining G_B. Prove this
by the two inequalities using a list maximum lemma and the existing
kernel-checked witnessValue_le_canonical theorem. No computation over
arbitrary raw tables is assumed here.

Reading a mapped mask list at the index m-1 yields its entry at m.
The encoding of a true age is the map of its values along the inverse
support masks (with an arbitrary default outside the valid mask list).
The dictionary is injective on capacity lists of the correct length
because every list position is the mask of a real support. It is
surjective onto all age functions by the encoding/readback theorem.
A list with positive entries at most three is canonical precisely
when its readback is a genuine integer graph age. One direction uses
the canonicalizer fixed-point theorem; the other uses the constant-one
age as a positive lower bound and the canonicalization identity.
This establishes exact all-support age semantics without positing a
finite list of valid ages.

## Scope

The new dictionary is candidate Lean source until checked. The full
transition dictionary (pointwise order, raw clips, ordered split and
survivor deletion) will build on these endpoints. The finite count
certificate is still not an ordinary triple BRD proof. No changes to
the merged nonedge theorem, manuscript markers, or pinned dependencies.
All predecessor workflows completed before the consolidated update.
