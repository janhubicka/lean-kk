# Deterministic visible terminal events

## Reduction of the whole-word proof

The numerical machine stores a remaining-splits counter in every state.
The actual terminal-set observation need not store it. At a fixed initial
state the counter is decremented exactly at each split and is unchanged
at covers and codes. Thus the projection of each accepted word to
(operation including its sort label, new width, full new age table)
is injective. This is proved by induction on the literal outgoing edges,
not by comparing numerical cardinalities.

Define the partial terminal-set reader at each cut as in the previous
module. Between two successive unique fronts F,G, equal widths and
equal full age tables give no event; equal widths and distinct age
tables give a cover. If the width grows by one, the structural split
label is the first index of the adjacent pair in G extending the same
member of F. If width decreases by one, the structural code label is
the index in F of the actual live terminal itself. All these conditions
depend only on the finite terminal set and chronological cut. No
prescribed history, checkpoint path or certificate is passed to the
reader.

At an actual ordered duplication, the only adjacent pair with equal
parents is the designated daughter pair. Given any common old prefix
for the pair, same-level common-extension uniqueness and old front
injectivity identify their parent indices. The finite label-map lemma
then identifies the split label. At a code the unique actual terminal
at that cut and old front injectivity identify the code label. A
classical choice for a satisfying label is therefore deterministic
on the constructed cuts. Malformed cuts can be sent to a default;
this is harmless for a lower-bound coloring, provided the constructed
histories are all read exactly.

The reader filters the terminal set at each cut, so adding a terminal
strictly before the cut leaves both consecutive fronts and the
structural code label unchanged. This is the precise suffix-invariance
needed when composing an actual code with the recursive completion.
The scan skips empty observations and concatenates on adjacent
intervals. A unique nonempty observation in an interval gives its
singleton word. The whole observation word scans from zero through
the largest actual coding level inclusive.

## Scope

The new candidate proofs identify the structural labels and observation
projection; they still require the local interval front witnesses and
the final whole-word induction. In particular no claimed persistent
coloring is established merely from the definition of the reader.
All new Lean source awaits CI. No changes to the accepted history
machine, numerical certificate, verified nonedge proof or manuscript.

## Actual cut-front witnesses

The second candidate module uses literal restrictions of the endpoint
target types, with no arbitrary choice of a representation. At a fixed
width, an old sorted front supplies order and two-sided occupancy passes
backwards along the refinements. Before a true split, use the section
omitting the positive daughter. Its prefix for each old parent extends
into every corresponding eventual branch, since the two daughters agree
below the real split. The section is surjective onto the old parent
labels, so no terminal is lost. After the split, both daughters have the
actual first differing bit and distinct-parent ordering persists. All
new-width branches are occupied. At the exact split cut the literal
before-front is the parent of the literal after-front, so the structural
label recovery theorem applies. A preceding terminal insertion is
proved invisible to the later reader by equality of the two active
filters. These are geometric witness lemmas, not an assumed history
trace equality.

## Exact interval and whole-word candidate (1 December, continuation)

The first exact-head build found an elementary residual arithmetic
obligation in `terminalEvent_code` (equality of a natural number
with itself plus two). The repair uses only the established width
tests and the unique chosen label.

The interval module derives the entire scan of each local transition
from its terminal-occupied endpoint. At a cover, full age equality is
equivalent to equality of its encoded table in width at most three.
At a split, the negative section is the unique occupied front up to the
true split; the full daughter front is unique after it. At a code,
occupation of the precode front follows by inserting the actual terminal;
every future terminal is later, so that insertion cannot affect the
suffix. Empty fronts after the last terminal give only neutral events.

The strengthened completion induction carries an endpoint H beyond all
terminals and the exact observation scan up to H. Each nonempty
inductive step prepends the singleton local scan to the recursive scan;
the code case uses the earlier-insertion invariance. The finite terminal
set's own maximum coding level can replace H since the intervening
empty-front cuts are neutral. This yields a root-level observation-word
reconstruction candidate. Injectivity of accepted observation words was
already included in the preceding batch.

These are candidate proofs pending exact-head CI. The lower-bound map
from graph copies to actual terminal sets and the sharp upper transfer
still require integration. The verified numerical enumeration and
nonedge theorem are unchanged.

## Ordinary graph lower-bound candidate

The next exact-head build passed the event module and reached the
cut-front geometry. Four dependent elaboration failures were reported:
the implicit restriction inequality, a width-dependent age rewrite,
and two rewrites through local names for the daughter section. These
are repaired by explicit witnesses and using the cut-front abbreviation
so its width reduces during elaboration. The interval proofs now name
their age equalities explicitly, avoiding transport through dependent
widths.

The new ordinary lower-bound module uses unordered independent subsets
with cardinality three and all-pairs nonadjacency. The observation
word of the canonical set of actual coding nodes is decoded to its
unique accepted history if one exists, with an arbitrary default
otherwise. The verified finite certificate supplies the bijection
between accepted histories and Fin 120487. The root trace reconstruction
is used separately for each history in each induced embedding. Its
terminal completion supplies a genuine independent source triple;
the image-level equation and uniqueness of original coding nodes
identify the target terminal set with the actual image of that triple.
Surjectivity of the single fixed colouring therefore follows, and
the usual palette-cardinality argument yields the lower bound.
Mutual induced embeddings transport the degree bound to any ordinary
Henson graph.

All new lower-bound theorems are candidates pending the exact-head
kernel and axiom checks. The matching upper bound is not asserted.

## Whole-history induction compiles; ordinary lower endpoint namespace repair

The next exact-head full build (58d206a) reached IndependentSmallLowerBound.
No error was reported by the compiler in the preceding terminal-cut,
interval or whole-trace modules. Six diagnostics in the last module
all concern the missing NonedgeBRD namespace for the original-code
map and lemma, or the incorrectly qualified HensonUniversality namespace.
The last rcases error is a consequence of the latter. The repair
changes only namespace resolution in that module. The axiom gate has
not yet completed successfully for the whole candidate batch.

## Generic retained-word reconstruction and upper interface

The existing nonedge source comparison depends on positive event
block lengths, coding labels and the selected columns. Its retained
table comparison theorem already allows arbitrary finite selected
tuples. IndependentRetainedWord generalizes the coordinate construction
from Boolean labels to Fin q, including the full retained code and each
coding prefix, without changing the existing verified pair proof.

IndependentSmallUpperSources defines native finite independent tuples
as unordered selected sets with chronological increasing indices.
The verified general resolvedDiarySelection_sources theorem supplies a
common inverse map and literal padded source codes for every such
tuple. Equal descriptor words, with the chronological code labels,
give equal source codes. The generic orbit and palette argument uses
the actual finite index type and one common global map per selected
tuple; the ordinary graph transfer is adapted from the verified
nonedge upper theorem.

The only triple-specific hypothesis in the new upper transfer is
NativeTripleSourceHistory: assigning an accepted history to every
native triple so equal histories determine all its source codes.
This is not yet proved. A proof must organize the ordered live prefix
classes at each resolved event, establish the exact cover, split and
independent code transitions, and identify the complete retained
block descriptor from the accepted history. In particular all mixed
survivor supports, not only pairs, enter the code test. The candidate
upper transfer is explicitly conditional, not a proof of the degree.

These new files and checks are pending CI; no new manuscript
verification marker is justified merely by their presence.
