# Independent-small split geometry: arbitrary finite fronts

## Predecessor check and targeted certificate repair

The root workflow 46306219804 at 29b3a52 reported that the explicit
rowCheck still failed to synthesize Decidable (a.next ∈ states cert).
The other reported goal is a direct consequence of the failed
elaboration. It is not an admitted mathematical proof in the committed
source. The generic maximal-clip module compiled; the dependent count
certificate and age/transition dictionaries were not built successfully.

Replace this last inferred list-membership decision by an explicit
List.any with decidable equality of states. Its equivalence to actual
membership is proved by taking the equality witness. Use the same
explicit membership check for the three initial-state certificates.
The row predicate, sum recurrence and accepted history language do
not change. All 15 predecessor workflows finished before this batch.

## Canonical age of a private split

The finite graph-age algebra does not need to be specialized to a
two- or three-sort table. Let B be a genuine K4 integer graph age,
and let J be the singleton of a distinguished new sort. Impose
the extra raw constraint B(J)≤2. This produces a genuine age, and
canonicalization changes no other support.

If B(J)≤2 the assertion is immediate. Otherwise B(J)=3.
Every support containing J has capacity 3 by monotonicity.
The clipped singleton has canonical capacity two by the unit
predecessor lemma. On a support omitting J use the disjoint
single-bound locality theorem. On a support containing J and some
other sort k, choose an actual normalized vector with mass two at J,
one at k and zero elsewhere. Every constraint containing J except
the singleton is bounded by three; the singleton constraint is
respected; all constraints omitting J need mass at most one. This
saturates the old capacity three. These arguments establish equality
of the canonicalizer with the clipped function on all supports,
and the genuine-age assertion follows because the constant-one
age lies below the clipped function.

Now take any finite old front and a map from new sorts to old sorts.
Extend the distinguished new sort privately, zero-padding all other
sorts, with the distinguished singleton rank changed to the minimum
of its previous rank and one (zero-based). For every nonsingleton
support, or a singleton other than the distinguished sort, an old
zero-padded branch forces the common pool below the old cutoff.
All positive and negative old bits then coincide with the image
support's complete old pool. The distinguished singleton has capacity
min(old capacity,2). Thus the raw age is literally the old raw age
pulled back along the sort map with that singleton clipped at two.
Using the checked arbitrary-sort-map canonical transport and the
extra-bound canonicalization lemma, this is exactly the pulled-back
old canonical age clipped at two. The preceding general lemma
proves that this is already canonical.

For an actual split, the map duplicates a single parent and is injective
on the other daughter and all other sorts. The proof applies even
if the original parent has maximal rank and other live sorts are
present. It does not assume that old raw mixed bounds are canonical.
The next step is to construct the private extension with the actual
rank-large fibres, synchronize, relabel the two daughters in target
lex order, and prove the immediate target split sandwich. That
checkpoint/chronological realization is NOT yet asserted by this
module. The two-terminal proof provides the underlying private
extension and synchronization tools.

## Scope

The new split-age results use the actual Henson type fronts and generic
integer ages, independently of the uncompiled mask dictionary. No
infinite triple BRD or general diary characterization is claimed.
New code awaits exact-head CI. The previously merged exact nonedge
degree and manuscript markers are unchanged.
