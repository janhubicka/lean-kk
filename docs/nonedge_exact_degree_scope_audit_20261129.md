# End-to-end audit of the direct nonedge degree theorem

## Immutable predecessor and remaining compiler issue

The exact head 60089394a6540e7425288f6ff3b0e8687e361aa8 was built by [root workflow 46207573611](https://github.com/janhubicka/lean-kk/actions/runs/46207573611). The successful module targets include NonedgeLowerChronology, NonedgeSharpUpper, NonedgeLowerRecord and NonedgeLowerSuffix. The sole reported source error is NonedgeLowerPair.lean line 109 ("No goals to be solved"): rewriting the coded coordinate of the pre-code tuple already closes the reflexivity goal. Delete the redundant le_refl tactic. No hypothesis, statement, colouring, transition, or mathematical construction changes. NonedgeLowerComplete did not receive a successful build because it imports the failed module. All fifteen workflows at the predecessor head finished before the new branch update.

## Adversarial mathematical and semantic checklist

1. The public endpoint is the unconditional ordinary theorem Kk.NonedgeBRD.degreeEq24_of_successor_diaries (G : SimpleGraph Nat) (hG : IsHenson4 G) : DegreeEq G 24. The only premise is the ordinary Henson characterization, not a diary characterization or an assumption about a privileged enumeration.
2. IsHenson4 combines true K4-freeness and the ordinary finite extension property. The explicit source is separately proved to be left-dense and to satisfy IsHenson4. No left-density premise is required of the arbitrary target model.
3. DegreeLE quantifies over every finite colouring of unordered two-element nonedge copies and allows arbitrary induced self-embeddings, not just increasing maps or special tree copies. DegreeEq asserts the bound and excludes *every* smaller natural bound. The checked equivalence with induced subcopies also ensures that all copies inside the chosen vertex set are counted.
4. The upper theorem uses the actual resolved fair enumeration and stabilized representative-source palette. It does not assume the lower colouring is unavoidable. This complete upper module already compiles at the predecessor.
5. The finite History subtype is defined by the unbounded accepted-word predicate, independently of 24. Its complete enumeration and cardinality theorem enter only as the palette size. The split-rank subtotals remain 16, 6, 2. The count is for unordered copies, not labelled embeddings; no factor-of-two conversion is applied.
6. The lower colouring is a single deterministic function on unordered nonedges. Its original-code and increasing-pair uniqueness lemmas identify it with the word read from genuine target coding endpoints. The choice of an accepted fallback history on invalid words does not restrict the domain of the colouring.
7. The lower construction works along an arbitrary injective induced map. It produces actual source coding originals and their target images, retaining both nonadjacency and the order of the chosen first and last code. It does not presume that source or target embeddings preserve every chronological index.
8. The target split orientation is obtained from the real least differing target bit. The left/right labels are kept in a pair of fronts, whereas the first coding label is a separate field. The common unary rank before the split and the exact canonical pair age immediately afterwards are derived from actual prefixes.
9. A genuine cover of complete canonical ages contributes exactly one event. Equal ages contribute no events. All support coordinates, including joint supports, enter the age calculation; equality of raw and canonical mixed bounds is not assumed.
10. The actual pair coding stage uses a verified legal erasure equation. The future survivor has a zero bit at the selected original. This zero bit is retained under extension, and the final unary code theorem chooses a true nonadjacent second original beyond the first. Prefix readouts persist through extensions.
11. The three inductions are over the literal accepted suffix, not over a preselected finite list of realizations. The root application is intended to realize every accepted word in every induced self-copy of the concrete model. This is the genuinely infinite lower-bound obligation; global surjectivity in the ambient graph alone would not suffice.
12. The last composition invokes the independently compiled upper bound and the lower unavoidable colouring, then mutual induced universality transports the exact least bound to all ordinary Henson models. It does not use the conditional history-canonization interface as an unproved premise.

## Axiom and source checks

At the predecessor, the central audit contains 1,890 distinct named reports. In particular it requests all of:

- Kk.NonedgeBRD.degreeLE24_of_successor_diaries
- Kk.NonedgeBRD.lowerPhysical_historiesOccur_constructed
- Kk.NonedgeBRD.lowerPhysical_unavoidable24_constructed
- Kk.NonedgeBRD.degreeEq24_constructed_of_successor_diaries
- Kk.NonedgeBRD.degreeEq24_of_successor_diaries

A focused static inspection of the history-count, upper, chronology, record, suffix, pair and complete Lean modules found no sorry, admit, native_decide, sorryAx, unsafe or new axiom/constant declarations. The separate source-coverage workflow succeeded at the predecessor. This static inspection is not a substitute for the kernel and transitive-axiom checks. The strict report parser rejects missing/duplicate/extra reports and every axiom except propext, Classical.choice and Quot.sound.

## Release and manuscript gate

Require a successful exact-head integrated build, all 1,890 expected standard-only transitive-axiom reports, source coverage, and confirmation of the exact checked tree before merging and promoting a nonedge-degree validation marker. The frozen black main manuscript is unchanged. Even a successful nonedge gate will not establish the full general K_ell diary characterization or the independent three-vertex count; those remain separate validation targets.

This note is a source-level mathematical/scope audit of the candidate proof. The final lower-bound composition is not yet certified by the kernel. Do not mark the exact degree as verified until the exact-head checks establish it.

## Final composition repair after f04fa89

The completed [root run 46210199275](https://github.com/janhubicka/lean-kk/actions/runs/46210199275) at f04fa89a50ee187eb19e0af88b098ad665270528 successfully compiled NonedgeLowerPair, in addition to NonedgeLowerRecord, NonedgeLowerSuffix, the entire earlier actual geometric construction, and NonedgeSharpUpper. The only reported compiler errors are three local elaboration failures in NonedgeLowerComplete. They are repaired as follows:

- Line 193: the induction step has exactly the old accepted suffix prefixed by one event. Rather than normalize the two list append expressions with different simp normal forms, apply congrArg (List.cons (.lowerOne q)) to the actual induction equality. The two lists are definitionally equal to the original concatenations because append recurses on its left argument.
- Line 254: explicitly change the Boolean adjacency identity to the same constructedHenson4 graph at both endpoints, then use the induced embedding's map_adj_iff. The previous simp left a definitional equality between the local graph alias and the actual graph.
- Line 273: beta-reduce the surjectivity witness goal explicitly to lowerPhysical_nonedgeRecord G ... (NonedgeCopy.map f A) = history before invoking the checked reader identity.

No theorem statement, record, numerical count, geometric construction or assumption changes. All fifteen predecessor workflows have finished before the single update. Source coverage passed. The final strict transitive-axiom audit is still pending; this is not yet a certified equality. No frozen main manuscript edits or promoted markers.
