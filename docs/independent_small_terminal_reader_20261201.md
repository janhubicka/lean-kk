# Deterministic terminal fronts and backward completion

## Exact predecessor check

Root run 46496293854 at 1863565 built the complete mathematical
transition dictionary and the ordered compatible split module, as
well as the finite cardinality certificate, actual age dictionary,
private and compatible split geometry and split chronology. The
only reported source errors are two uses of hp in
independentPast_insert, both at line 77. A dependent rfl pattern
substituted the distinguished code index instead of the quantified
past member. Explicitly name the insert alternatives and substitute
only the quantified p or q. No proof statement, number or event
definition changes. The dependent checkpoint-transition module was
blocked. The central transitive-axiom audit did not run.

## Terminal-set readout: the single-colouring issue

For an actual finite terminal set A of target coding types, the
active types at a cut k are its members of level at least k. A front
at k must consist of distinct actual types of level k, ordered by
true target lexicographic order, with exactly the following
two-sided coverage: each active terminal extends a front node,
and each front node extends to at least one active terminal.

This is not a proposed history or a freely selected envelope.
It is determined uniquely by A and k. Two types of the same
level extending into a common terminal agree on all old bits and
are equal. The two coverage directions therefore give a bijection
between the labels of two candidate fronts. The bijection preserves
strict order because strict first-difference lex order is asymmetric.
The sizes agree. Moreover, a strictly increasing bijection of
finite initial segments preserves each index: the elements below
i correspond bijectively to those below its image, whose cardinalities
are the two index values. Hence both labelled fronts agree literally,
including their width. This argument works at arbitrary finite width.

The partial reader chooses the unique front if one exists, and
returns none otherwise. Its value depends only on the terminal
set and cut, not on the compatible checkpoint construction. A
front observation encodes the complete actual age of the chosen
front. Since every terminal is represented, neither a duplicate
prefix nor an unoccupied branch can artificially change the count.

## Backward gluing

Define a future terminal completion of a compatible checkpoint.
It contains future source originals and actual target coding types
with the same image levels, disjoint from the past. Their union with
the past is independent in both graphs. Both coverage directions
hold at the old target checkpoint. For covers and splits a completion
at the next checkpoint gives a completion at the old one: compose
the extensions along the surjective parent map (identity or collapse).
Surjectivity is essential for the old branches to be occupied.

At code j, prepend the actual target coding type pre(j) to the
terminal set of the survivor completion and the actual source
original x.level to its source set. The recursive completion is
disjoint from the enlarged past; thus x.level is new. All future
terminal levels are at least the later target checkpoint and
strictly exceed this code. So the target insertion is also new.
The independence of the whole enlarged set is inherited, not
assumed; the source/target image identity follows by inserting the
same actual coding coordinate. Every precode sort has a descendant:
the coded sort is represented by itself, and the others by the
order-preserving survivor deletion. Extend backward to the old front.
The terminal cardinality increases by exactly one.

An auxiliary interval lemma now shows that whenever a completed
terminal set occupies every endpoint branch, the intermediate
actual restrictions are its unique sorted front whenever the
old front's distinctness/order is retained. The complete prefix
age is the old chronological readout of those terminal descendants.

## Remaining work

These new candidate lemmas provide the backward half of the induction
and the uniqueness of the per-cut reader. The next step is to compose
them along every accepted finite word, including the split's exact
two-width interval geometry, and define the unique event word from
successive canonical cut fronts. In particular we still must prove
the global reader reconstructs the prescribed labels and transitions,
not merely existence of a final independent set. The sharp upper
transfer is separate. All new code awaits CI. No manuscript marker
or merged nonedge source is changed.

## Implemented accepted-suffix completion

IndependentSmallTerminalCompletion now defines the completion record,
its empty, parent-map pullback and actual code-insertion constructors,
and the theorem independentCheckpoint_terminal_completion. The proof
inducts on the accepted word, explicitly decomposes the actual outgoing
edge and uses certificate closure only to retain legal numerical states.
Each genuine local transition supplies the next checkpoint. Backward
gluing returns a fresh independent source set of cardinality
width+remaining, its actual target terminal types with the exact image
levels, and full two-sided coverage of the original live front.
The frontAt theorem connects this to the unique terminal-set reader.

This completes a candidate induction for terminal-set existence and
occupancy, not the stronger trace equality. In particular the proof of
whole-word unavoidability must still retain the event cut information
and verify the reader at every intermediate cut; the present theorem's
conclusion deliberately does not claim that. No upper transfer is
asserted. These new sources await compilation and the strict gate.

## Next exact trace-equality interface

Use the terminal set's unique front at each cut k and k+1. Define the
observable transition by its actual width change, the entire canonical
age table and the following structural label: a code is the unique
actual terminal at level k and its index in the old front; a split is
the unique old prefix with two extensions in the new front. For the
constructed histories these structural cases cannot overlap: the
local checkpoints ensure that the code interval has no split, the
split interval has no code, and cover intervals have neither. A cover
is then exactly the single strict full-age change at fixed width.
The remaining split count in the finite state is determined by the
number of future terminals minus live width, so it need not be an
extra input to the observable reader. To prove recovery, strengthen
the accepted-suffix induction to retain the literal event word read
from the final completion, using the existing interval lemma and
the first-disagreement split geometry to construct cut-front witnesses.
When adding a code at level c, it is absent from every later active
terminal filter, since those cuts are greater than c. Thus the
recursive suffix's reader is unchanged. This is the planned stronger
induction; the present terminal-completion theorem does not prove it.
