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
