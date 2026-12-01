# Finite independent-set history machine: certificate design

## Scope

The verified nonedge result is preserved at merged main
9007017cd9c04f26ceef520f317a5bc522d1143b. This branch develops the next
milestone, the finite width-at-most-three recurrence, separately.

The independently executed computation exhaustively compared maximal
one-unit canonical clips with the full Hasse diagrams. It produced 3, 13,
103 ages; 2, 18, 242 covers; 1, 6, 39 labelled code transitions; counts
1, 24, 120487 and split subtotals (16,6,2), (119147,1324,16). Exactly 112
states were reached from the three initial states. The new Lean checker
does not rely on those Python numbers as axioms.

## Literal finite state machine

Use positive support masks 1,...,2^d-1, and the entire ordered table of
capacities. Enumerate all base-four weight vectors on d sorts with total
mass at most three. For each support, the canonical bound is the maximum
mass of a vector satisfying all support inequalities. This includes
multiple vertices of the same sort, and all triple constraints.

Compute each possible positive unit clip, canonicalize, deduplicate, then
retain only maximal strict candidates. The previous generic candidate
cover-search lemma proves why this is exactly the Hasse diagram. For a
split, use the ordered collapse map and cap only the positive daughter's
singleton by two. For a code, test the complete erasure equation and
singleton capacity one; use the order-preserving deletion map. Edges carry
both the operation label and successor state. Two splits or codes with
the same resulting state still count separately; identical cover targets
do not. A terminal state has zero live sorts and zero remaining splits.

## Counting without materializing 120487 histories

Define unbounded acceptance on a list of labelled successor edges. Define
the ordinary finite enumerator by fuel, taking the disjoint union of
each successor's enumerator with that edge prepended. Induct on fuel to
prove its membership criterion: accepted and length at most fuel. The
disjointness is literal first-edge inequality, so its cardinality equals
the bounded sum recurrence. None of these definitions contains the
desired answer.

Supply a finite certificate consisting of reachable states with proposed
counts, split into small chunks. Each row's check verifies legal positive
canonical profile, all successors listed, strict descent of the measure
100*s+30*d+sum(capacities), and its exact sum recurrence. The checker
computes the outgoing edges independently from the state, not from the
certificate. The numerical values and state list are certificate data.
Induction on fuel at least the measure proves agreement between the
certificate and the recurrence. A second induction proves every accepted
word has length at most that measure. Thus soundness/completeness is not
an assumed completeness of the certificate: closure and well-founded
descent imply it. Compare the counts with the actual finite history set
using the disjoint-union proof. No native_decide, unchecked external
oracle, or giant explicit history list is intended.

## Boundary

This is a candidate implementation until CI checks it. The next
semantic layer must identify the mask/weight tables and split, cover,
code transitions with the generic integer-graph-age definitions,
then compare the width-two machine with NonedgeHistory. The generic
maximal-clip characterization is supplied on this branch. The width
three geometric realization and full retained upper characterization
are separate tasks. Even a verified finite recurrence does not establish
the ordinary independent triple BRD. No manuscript markers are changed.
