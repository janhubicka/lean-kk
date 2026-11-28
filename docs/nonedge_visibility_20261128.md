# Exact visibility of the actual nonedge history (28 November 2026)

The focused CI run for d7d6dad compiled the first separating marker, all pair transition formulas, native retention equivalence, deterministic block decoder and actual pair descriptors. The only reported blocker at that stage was NonedgeUnaryTransitions: the literal arithmetic goal 3-1=min 3 2 and an upper-bound proof whose local F alias was not recognized by omega. Both are addressed together.

The actual parser emits exactly the events selected by the existing retention rule. There are four checks:

* Before the first split, every position in a whole earlier block lies before the earliest differing column, so the complete native post-old columns are equal on both terminals. The pre-old columns are also equal. Pulling back the unary age by the constant map from two labels to one, and using equality of the literal columns, gives a constant two-label canonical age. Thus its equality at the two ends is equivalent to equality of the unary rank. The no-split condition is automatic.
* At the first marker the old columns agree and the new bit differs. The marker is retained, even if it does not change any age.
* After the split and before the first code the separating bit remains in the old pool. Distinct occupied classes cannot satisfy the premise of the no-split test; identical labels trivially satisfy its conclusion. The age-equality test is equivalent to equality of the pair profiles, and label swapping preserves profile equality.
* After the first code only the survivor is in the selected future list. The no-split test is vacuous and the unary rank determines all age equality.

The two selected codes are retained by the actual selected-code rule, while any other coding event is omitted and its projected age is unchanged by saturation. The emitted phase label is consequently nonempty exactly when the actual keep flag is true. This is proved for every occurrence up to and including the later selected code, not just for a preselected list of retained occurrences.

The current candidate module states this precise equivalence and the local lemmas above. It relies on the actual history machinery of the preceding batch, whose complete build is still blocked until unary compilation is repaired. It does not yet assert equality of the entire actual block word with the decoder: next connect the literal per-event descriptors to the decoder, use chronological concatenation and the checked graph reconstruction, then apply the source palette transfer. The lower bound remains independent.

No new checked manuscript markers; no new enumeration or change to the verified 24-history type. New Lean endpoints await exact-head CI.
