# Literal projected transition descriptors and independent coding (28 November 2026)

## Goal

The previous selected-only envelope construction makes sharp retention
independent of the extra real cap. To finish the exact characterization
one must identify each retained chronological event with a legal diary
transition AND reconstruct its literal retained graph. This batch works
on those local transitions, rather than introducing more general
envelope abstractions.

## Essential support and actual block size

For distinct selected old classes, injective support pullback preserves
genuine covers or equality. In the strict case, the entire minimal
changed support survives. Its unique preimage is the minimal changed
support of the projected cover: any proper sub-support has a proper
image by injectivity, so cannot change by the full certificate's
minimality. Membership of a selected class in this preimage is equivalent
to membership in the full support. The actual cover block's birth bits
are exactly that membership test. Its length is 3 minus the lower
capacity of the essential support, by the actual cover size certificate.
Thus no arbitrary block length or support mask remains after projection.

Pre-old validity is derived from the native event certificates.
For markers use the actual simultaneous refinement extension and
restrict to the earlier marker subset. A singleton target is disjoint
from the pre-old pool and can be adjoined without creating K4. A clique
in its old neighbourhood has size at most two; hence the raw bounds
are positive and their canonicalization is a genuine age. The same
argument works after auxiliary blocks. An empty positive support
leaves every nonempty common-old-neighbourhood unchanged.

## First split and later marker

If two selected terminals have identical complete old columns, the raw
common-neighbour capacities on the three supports are literally equal.
Their raw bound b is at most three; a normalized vector with mass b on
one coordinate is admissible and attains that capacity. Consequently
the genuine canonical profile is (b,b,b). This includes multiplicities:
it is not two independent copies of the old unary bound.

At the first split, orient the two actual terminals as negative then
positive. The marker is a singleton isolated from the entire old pool.
Its literal age effect is the complete canonical clipping of the
positive singleton at capacity two. The existing profile/witness
equivalence and finite marker clip calculation identify this exactly
with splitProfile. For later markers, two positive distinct old classes
are impossible by the single-class marker theorem. The positive mask
is therefore empty or one singleton. Empty support is neutral; the
nonempty effect is the corresponding singleton clip, which is either
equality or a genuine pair cover. In the strict case the block length
is one and the clip's support is that singleton.

## Independent coding: the mixed-support equation

Saturation equates the permitted old age to the actual future clique
capacities. A coded class is the singleton {r}. Let v be a surviving
terminal nonadjacent to r. The coding bit is constant on v's entire
old class, so r has no neighbours in that class. Any clique in the
union of the coded and survivor classes either lies in the survivor
class or consists solely of r. The survivor class is occupied, so its
capacity is at least one. Hence the joint capacity equals the survivor
capacity. Together with the checked singleton capacity, this proves
the exact independent code-left transition conditions (after labelling
the coded terminal first); code-right is its symmetric relabelling.
Actual saturated survivor neutrality was previously proved.

## Scope / adversarial checks

* All statements concern the literal native event or canonical integer
  ages. The finite count of 24 is not recomputed or assumed to be a
  count of projected occurrences.
* Restriction must use distinct occupied-class representatives. Before
  splitting, equal-column terminal lists have a duplicated unary
  capacity rather than an injective two-sort restriction.
* A marker may have zero projected positive support. It is omitted;
  no fictitious empty integer support is introduced.
* The first split's labels are its negative/positive children, NOT
  the chronological coding order. Subsequent coding order must be
  remembered by the history machine.
* No selected age change is inferred merely from a nonzero marker bit.
* Need to complete the native-to-chronological descriptor transport,
  choose the representatives and split orientation, and assemble the
  complete legal history (including unary covers and last coding).
  Then concatenate the descriptors and prove selected ranks and full
  retained table equality, and invoke the Ramsey transfer.
* The separate lower unavoidability proof and arbitrary K_k constructor
  remain open. New proofs are candidates until exact-head Lean CI.
* One coherent batch is prepared while the preceding integration
  build is still running; do not count these as verified or trigger
  repeated competing workflow runs.


## Integration repair

A completed focused job of the preceding head (run 46152481970) reported the PairSupportKind derived Fintype transparency error, a deterministic elaboration timeout at the cover projection endpoint, the semireducible age rewrite, and a singleton-cardinality proof with a local free variable. This batch replaces the finite enumeration instance by an explicit three-element finset, supplies all cover restriction arguments, uses a typed equality directly instead of the failing rewrite, and proves the singleton filter equality explicitly. No new exact-head verification is claimed.
