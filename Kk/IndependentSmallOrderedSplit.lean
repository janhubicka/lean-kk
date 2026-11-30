import Kk.IndependentSmallSplitChronology
import Mathlib.Tactic

/-!
# Target-order-compatible arbitrary-front split

Only the two new daughters can require reorientation. At low rank
the entire split age is invariant under their simultaneous swap.
-/

namespace Kk
open HensonOneType

theorem lowerPhysical_parent_swap {d n : Nat}
    (pi : Fin n → Fin d) (a b : Fin n) (hParent : pi a = pi b)
    (i : Fin n) :
    pi (Equiv.swap a b i) = pi i := by
  by_cases ha : i = a
  · subst i
    rw [Equiv.swap_apply_left,hParent]
  · by_cases hb : i = b
    · subst i
      rw [Equiv.swap_apply_right,hParent]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Pulling a support through a parent-preserving relabeling does
not change its image, even for the nonsingleton mixed supports. -/
theorem lowerPhysical_supportImage_parent_swap {d n : Nat}
    (pi : Fin n → Fin d) (a b : Fin n) (hParent : pi a = pi b)
    (T : IntegerGraphSupport n 4) :
    integerGraphSupportImage pi (integerGraphSupportImage (Equiv.swap a b) T) =
      integerGraphSupportImage pi T := by
  classical
  apply Subtype.ext
  change (T.1.image (Equiv.swap a b)).image pi = T.1.image pi
  rw [Finset.image_image]
  have hFun : pi ∘ (Equiv.swap a b : Fin n → Fin n) = pi :=
    funext (lowerPhysical_parent_swap pi a b hParent)
  rw [hFun]

/-- At nonmaximal parent rank, the singleton cap is redundant,
so the full canonical split age is invariant under daughter swap. -/
theorem lowerPhysical_split_age_swap {d n : Nat}
    (F : IntegerGraphSupport d 4 → Nat)
    (pi : Fin n → Fin d) (a b : Fin n) (hParent : pi a = pi b)
    (hCap : F (trackFSingletonSupport d 4 (pi b) (by decide)) ≤ 2) :
    (fun T => integerAgeLowerAt n 4
        (fun S => F (integerGraphSupportImage pi S))
        (trackFSingletonSupport n 4 b (by decide)) 2
        (integerGraphSupportImage (Equiv.swap a b) T)) =
      integerAgeLowerAt n 4
        (fun S => F (integerGraphSupportImage pi S))
        (trackFSingletonSupport n 4 b (by decide)) 2 := by
  classical
  let C : IntegerGraphSupport n 4 → Nat := fun T => F (integerGraphSupportImage pi T)
  let J := trackFSingletonSupport n 4 b (by decide)
  let D := integerAgeLowerAt n 4 C J 2
  have hImage : integerGraphSupportImage pi J =
      trackFSingletonSupport d 4 (pi b) (by decide) := by
    apply Subtype.ext
    change ({b} : Finset (Fin n)).image pi = {pi b}
    simp
  have hCJ : C J ≤ 2 := by
    change F (integerGraphSupportImage pi J) ≤ 2
    rw [hImage]
    exact hCap
  have hD : D = C := by
    funext T
    by_cases h : T = J
    · subst T
      simp only [D,integerAgeLowerAt,if_pos rfl,Nat.min_eq_left hCJ]
    · simp [D,integerAgeLowerAt,h]
  change (fun T => D (integerGraphSupportImage (Equiv.swap a b) T)) = D
  rw [hD]
  funext T
  change F (integerGraphSupportImage pi (integerGraphSupportImage (Equiv.swap a b) T)) =
    F (integerGraphSupportImage pi T)
  rw [lowerPhysical_supportImage_parent_swap pi a b hParent]

/-- Actual old target ordering persists across distinct parents.
Only the prescribed pair of daughters needs a new lex comparison. -/
theorem lowerPhysical_target_sorted_after_split {d n : Nat}
    {E : Nat → Nat → Bool}
    (v : Fin d → HensonOneType 4 E) (w : Fin n → HensonOneType 4 E)
    (pi : Fin n → Fin d) (a b : Fin n)
    (hSorted : IsTargetLexSorted d 4 E v)
    (hOrder : ∀ i j, i < j → pi i < pi j ∨ (i = a ∧ j = b))
    (hExt : ∀ i, v (pi i) ≤ w i) (hLex : lexBefore (w a) (w b)) :
    IsTargetLexSorted n 4 E w := by
  intro i j hij
  rcases hOrder i j hij with h | ⟨rfl,rfl⟩
  · exact lexBefore_of_extensions (hExt i) (hExt j) (hSorted _ _ h)
  · exact hLex

/-- Full compatible split endpoints in true target lex order.
Source labels are permuted together with target labels, not
independently, so the actual compatible coding fibres are retained. -/
theorem lowerPhysical_compatible_ordered_front_split
    (d n m cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : Fin d → HensonOneType 4 Esrc) (v : Fin d → HensonOneType 4 Etgt)
    (hu : ∀ i, (u i).level = m) (hui : Function.Injective u)
    (hRank : ∀ i, rank (v i) = rank (u i))
    (hLarge : ∀ i, RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i))
    (pi : Fin n → Fin d) (a b : Fin n) (hab : a ≠ b)
    (hParent : pi a = pi b)
    (hPi : ∀ i j, i ≠ b → j ≠ b → pi i = pi j → i = j)
    (hSorted : IsTargetLexSorted d 4 Etgt v)
    (hOrder : ∀ i j, i < j → pi i < pi j ∨ (i = a ∧ j = b)) :
    ∃ H M : Nat, ∃ U : Fin n → HensonOneType 4 Esrc,
      ∃ V : Fin n → HensonOneType 4 Etgt,
      cutoff ≤ H ∧
      (∀ i, (U i).level = M ∧ u (pi i) ≤ U i) ∧
      (∀ i, (V i).level = H ∧ v (pi i) ≤ V i ∧
        rank (V i) = rank (U i) ∧
        RankLargeness.Large rank
          (sourceCodingFibre (E := Esrc) Etgt e (V i)) (rank (U i)) (U i)) ∧
      Function.Injective U ∧ Function.Injective V ∧
      IsTargetLexSorted n 4 Etgt V ∧ lexBefore (V a) (V b) ∧
      trackFPhysicalFrontCanonicalAge n 4 M Esrc U =
        integerAgeLowerAt n 4
          (fun T => trackFPhysicalFrontCanonicalAge d 4 m Esrc u
            (integerGraphSupportImage pi T))
          (trackFSingletonSupport n 4 b (by decide)) 2 ∧
      trackFPhysicalFrontCanonicalAge n 4 H Etgt V =
        integerAgeLowerAt n 4
          (fun T => trackFPhysicalFrontCanonicalAge d 4 m Esrc u
            (integerGraphSupportImage pi T))
          (trackFSingletonSupport n 4 b (by decide)) 2 := by
  classical
  obtain ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,hB,hOther,hUS,hVS⟩ :=
    lowerPhysical_compatible_front_split d n m cutoff Esrc Etgt hSrcAvoid hDense
      hAvoid e he hInduced u v hu hui hRank hLarge pi b hPi
  have hNe : V a ≠ V b := fun h => hab (hVI h)
  rcases lowerPhysical_lex_or_reverse (V a) (V b)
    ((hV a).1.trans (hV b).1.symm) hNe with hLex | hRev
  · exact ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,
      lowerPhysical_target_sorted_after_split v V pi a b hSorted hOrder
        (fun i => (hV i).2.1) hLex,hLex,hUS,hVS⟩
  · have hA := hOther a hab
    have hLow : rank (u (pi b)) ≤ 1 := by
      by_contra hn
      have hCap := lowerPhysical_rank_add_capacity (u (pi b))
      rw [hParent] at hA
      have hTwo : rank (V a) = 2 := by omega
      exact lowerPhysical_rank_two_not_lex_later (V b) (V a) hTwo hRev
    let F := trackFPhysicalFrontCanonicalAge d 4 m Esrc u
    let D := integerAgeLowerAt n 4
      (fun T => F (integerGraphSupportImage pi T))
      (trackFSingletonSupport n 4 b (by decide)) 2
    have hCap : F (trackFSingletonSupport d 4 (pi b) (by decide)) ≤ 2 := by
      change trackFPhysicalFrontCanonicalAge d 4 m Esrc u
        (trackFSingletonSupport d 4 (pi b) (by decide)) ≤ 2
      rw [lowerPhysical_singleton_rank d m Esrc u hu (pi b)]
      omega
    let tau : Equiv.Perm (Fin n) := Equiv.swap a b
    have hMap (i : Fin n) : pi (tau i) = pi i :=
      lowerPhysical_parent_swap pi a b hParent i
    have hInvariant : (fun T => D (integerGraphSupportImage tau T)) = D :=
      lowerPhysical_split_age_swap F pi a b hParent hCap
    have hSwapAge {E : Nat → Nat → Bool} (k : Nat)
        (w : Fin n → HensonOneType 4 E)
        (hw : trackFPhysicalFrontCanonicalAge n 4 k E w = D) :
        trackFPhysicalFrontCanonicalAge n 4 k E (fun i => w (tau i)) = D := by
      change lowerPhysical_readAge (fun i => w (tau i)) k = D
      rw [lowerPhysical_readAge_map w k tau]
      change (fun T => trackFPhysicalFrontCanonicalAge n 4 k E w
        (integerGraphSupportImage tau T)) = D
      rw [hw]
      exact hInvariant
    let U' : Fin n → HensonOneType 4 Esrc := fun i => U (tau i)
    let V' : Fin n → HensonOneType 4 Etgt := fun i => V (tau i)
    have hU' (i : Fin n) : (U' i).level = M ∧ u (pi i) ≤ U' i := by
      simpa only [U',hMap] using hU (tau i)
    have hV' (i : Fin n) : (V' i).level = H ∧ v (pi i) ≤ V' i ∧
        rank (V' i) = rank (U' i) ∧
        RankLargeness.Large rank
          (sourceCodingFibre (E := Esrc) Etgt e (V' i)) (rank (U' i)) (U' i) := by
      simpa only [U',V',hMap] using hV (tau i)
    have hLex' : lexBefore (V' a) (V' b) := by
      change lexBefore (V (Equiv.swap a b a)) (V (Equiv.swap a b b))
      rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact hRev
    have hUS' : trackFPhysicalFrontCanonicalAge n 4 M Esrc U' = D :=
      hSwapAge M U hUS
    have hVS' : trackFPhysicalFrontCanonicalAge n 4 H Etgt V' = D :=
      hSwapAge H V hVS
    exact ⟨H,M,U',V',hCut,hU',hV',hUI.comp tau.injective,hVI.comp tau.injective,
      lowerPhysical_target_sorted_after_split v V' pi a b hSorted hOrder
        (fun i => (hV' i).2.1) hLex',hLex',hUS',hVS'⟩

/-- Combine actual compatible endpoint existence, target orientation,
and the exact chronological split theorem. The two neutral intervals
are conclusions, not hypotheses. -/
theorem lowerPhysical_compatible_chronological_front_split
    (d n m mt cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : Fin d → HensonOneType 4 Esrc) (v : Fin d → HensonOneType 4 Etgt)
    (hu : ∀ i, (u i).level = m) (hv : ∀ i, (v i).level = mt)
    (hui : Function.Injective u)
    (hRank : ∀ i, rank (v i) = rank (u i))
    (hLarge : ∀ i, RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i))
    (hOld : lowerPhysical_readAge u m = lowerPhysical_readAge v mt)
    (pi : Fin n → Fin d) (sigma : Fin d → Fin n)
    (a b : Fin n) (hab : a ≠ b) (hParent : pi a = pi b)
    (hSection : ∀ i, pi (sigma i) = i) (hAvoidB : ∀ i, sigma i ≠ b)
    (hPi : ∀ i j, i ≠ b → j ≠ b → pi i = pi j → i = j)
    (hSorted : IsTargetLexSorted d 4 Etgt v)
    (hOrder : ∀ i j, i < j → pi i < pi j ∨ (i = a ∧ j = b)) :
    ∃ H M s : Nat, ∃ U : Fin n → HensonOneType 4 Esrc,
      ∃ V : Fin n → HensonOneType 4 Etgt,
      cutoff ≤ H ∧
      (∀ i, (U i).level = M ∧ u (pi i) ≤ U i) ∧
      (∀ i, (V i).level = H ∧ v (pi i) ≤ V i ∧
        rank (V i) = rank (U i) ∧
        RankLargeness.Large rank
          (sourceCodingFibre (E := Esrc) Etgt e (V i)) (rank (U i)) (U i)) ∧
      Function.Injective U ∧ Function.Injective V ∧ IsTargetLexSorted n 4 Etgt V ∧
      lowerPhysical_readAge U M =
        integerAgeLowerAt n 4
          (fun T => lowerPhysical_readAge u m (integerGraphSupportImage pi T))
          (trackFSingletonSupport n 4 b (by decide)) 2 ∧
      lowerPhysical_readAge V H = lowerPhysical_readAge U M ∧
      mt ≤ s ∧ s < H ∧
      (∀ x, x < s → (x ∈ (V a).neighbours ↔ x ∈ (V b).neighbours)) ∧
      s ∉ (V a).neighbours ∧ s ∈ (V b).neighbours ∧
      (∀ k, mt ≤ k → k ≤ s →
        lowerPhysical_readAge (fun i => V (sigma i)) k = lowerPhysical_readAge v mt) ∧
      (∀ k, s+1 ≤ k → k ≤ H →
        lowerPhysical_readAge V k = lowerPhysical_readAge U M) := by
  obtain ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,hSorted',hLex,hUS,hVS⟩ :=
    lowerPhysical_compatible_ordered_front_split d n m cutoff Esrc Etgt
      hSrcAvoid hDense hAvoid e he hInduced u v hu hui hRank hLarge
      pi a b hab hParent hPi hSorted hOrder
  have hSource : lowerPhysical_readAge U M =
      integerAgeLowerAt n 4
        (fun T => lowerPhysical_readAge u m (integerGraphSupportImage pi T))
        (trackFSingletonSupport n 4 b (by decide)) 2 := hUS
  have hTarget : lowerPhysical_readAge V H = lowerPhysical_readAge U M :=
    hVS.trans hUS.symm
  have hEnd : lowerPhysical_readAge V H =
      integerAgeLowerAt n 4
        (fun T => lowerPhysical_readAge v mt (integerGraphSupportImage pi T))
        (trackFSingletonSupport n 4 b (by decide)) 2 := by
    rw [hTarget,hSource,hOld]
  obtain ⟨s,hms,hsH,hAgree,hNeg,hPos,hBefore,hAfter⟩ :=
    lowerPhysical_target_front_split_intervals mt H v V pi sigma a b hab hParent
      hSection hAvoidB hPi hv (fun i => (hV i).1) (fun i => (hV i).2.1)
      hLex hEnd
  refine ⟨H,M,s,U,V,hCut,hU,hV,hUI,hVI,hSorted',hSource,hTarget,
    hms,hsH,hAgree,hNeg,hPos,hBefore,?_⟩
  intro k hk hkH
  rw [hAfter k hk hkH,← hOld,← hSource]

end Kk
