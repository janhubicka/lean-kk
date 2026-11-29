# Ordinary nonedge split construction (English proof and adversarial scope)

## Verified predecessor

Root run 46203342992 at 086f814 built NonedgeLowerJointCover, NonedgeActualWord, NonedgeHistorySources and NonedgeSharpPalette successfully. Its sole reported compiler error is at NonedgeSharpUpper line 55: the restricted simp set leaves the diagonal conditional on True unreduced. Use ordinary simp with gPlusHensonEdge. The integrated root and central axiom gate still have to pass; the upper theorem has not been certified.

## Two genuine source daughters and synchronized endpoints

The current source and target one-types u,v have the same zero-based rank r, and the genuine source coding fibre for v is rank-large above u. Distinguish two cases.

If r <= 1, the old neighbour clique capacity is at least one, since the capacity plus r is exactly two. Choose an actual new isolated original q after u.level using source left density, with zero links to every earlier original. Adding q to u.neighbours leaves its clique capacity unchanged (the existing no-growth lemma), hence gives a consistent proper extension z of the same rank. The same target fibre stays large above z by cone monotonicity; take t=v.

If r=2, use the verified actual compatible rank-drop theorem to choose a genuine source refinement z of rank one, a target refinement t of rank one, and a continued rank-one-large fibre. The rank drop implies the neighbour set is strictly changed. It is not necessary that z adds exactly one original. In both cases zero-pad u to the level of z to form a distinct negative source daughter a; the positive source daughter is z. The two source neighbourhoods are nested. Keep the target pre-types v,t, with no presupposed target split coordinate.

The left singleton raw capacity is r+1; the right is min(r,1)+1. The joint common pool is exactly the left neighbour set, so its raw capacity is r+1. This raw triple is already canonical, by the independently checked splitProfile_isProfile and canonical_fixed. Apply the complete compatible synchronization theorem to the two distinct source daughters and target pre-types. It gives common source and target levels, true extensions, source and target injectivity, rank-large actual fibres, and equal full canonical ages equal to splitProfile(r). This conclusion deliberately initially uses source labels; the induced embedding need not preserve source lex order.

## Actual target first difference, with ordered endpoints

For any two distinct target types at the same level, find their least disagreeing old bit. It gives one of the two target lex orders. A rank-two type has empty positive neighbourhood, so when one daughter has rank two it is necessarily the lexically negative one. At ranks zero and one, the two singleton ranks and the split profile are symmetric; the eventual induction may relabel the complete synchronized pair, not just its individual ranks.

For ordered target daughters extending v, with left rank r and right rank min(r,1), their least separating coordinate p is not below v.level. At level p the daughters have the same restricted type. Its rank equals r, by the genuine rank sandwich between v and the left endpoint. The negative daughter at p+1 still has rank r; the positive daughter at p+1 has rank at least its endpoint rank, at most r, and at most one since the new positive bit is a genuine original. Hence its rank equals min(r,1). The two restricted positive pools are nested, by all earlier bits agreeing and the separating bits being 0,1. The raw nested-pair argument above gives exactly splitProfile(r) at p+1. All these assertions use the real target prefix, not an image of the source's q. The age equality at the synchronized endpoint then allows the existing prefix sandwich to exclude later hidden age changes; before the split the common unary rank is constant.

## Scope

This batch supplies actual compatible split endpoints and exact local target split geometry under an explicitly ordered endpoint hypothesis. The final simultaneous relabeling in the equal-rank case, assembly into the full target history, and the actual two coding transitions still require composition. No assertion of unavoidable colours, full strict axiom audit, or exact BRD follows from these candidates. The frozen manuscript remains unchanged. Local Lean is unavailable; only one branch update will be made after all predecessor workflows finish.
