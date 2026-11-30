import Kk.IndependentSmallPrivateSplit
import Mathlib.Tactic

/-!
# Compatible split checkpoints for arbitrary finite fronts

One privately refined daughter, all other parents zero-padded,
then simultaneous synchronization on actual rank-large fibres.
The source labels are retained here; actual target orientation is
the next chronological step.
-/

namespace Kk
open HensonOneType

/-- The only split-specific unary ingredient. At a nonmaximal rank
the new daughter can keep its rank; at rank two it drops to one.
In either case it is a proper positive-neighbour extension. -/
theorem lowerPhysical_compatible_private_daughter
    (cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : HensonOneType 4 Esrc) (v : HensonOneType 4 Etgt)
    (hRank : rank v = rank u)
    (hLarge : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u) :
    ∃ (z : HensonOneType 4 Esrc) (t : HensonOneType 4 Etgt),
      u ≤ z ∧ z.neighbours ≠ u.neighbours ∧ rank z = min (rank u) 1 ∧
      v ≤ t ∧ rank t = rank z ∧
      RankLargeness.Large rank (sourceCodingFibre (E := Esrc) Etgt e t)
        (rank z) z := by
  by_cases hLow : rank u ≤ 1
  · obtain ⟨z,hz,hzr,hne⟩ := lowerPhysical_isolated_same_rank_daughter
      Esrc hSrcAvoid hDense u hLow
    refine ⟨z,v,hz,hne,hzr.trans (Nat.min_eq_left hLow).symm,
      le_refl _,hRank.trans hzr.symm,?_⟩
    rw [hzr]
    exact RankLargeness.large_mono_cone rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u z hz hLarge
  · have hTwo : rank u = 2 := by
      have hCap := lowerPhysical_rank_add_capacity u
      omega
    obtain ⟨t,z,ht,_hCut,hz,hDrop,hEq,hZLarge⟩ :=
      k4_sourceCodingFibre_continue_drop_rank Esrc Etgt hAvoid e he hInduced
        v cutoff u (by omega) hLarge
    have hZ : rank z = min (rank u) 1 := by omega
    have hne : z.neighbours ≠ u.neighbours := by
      intro h
      have hh : rank z = rank u :=
        congrArg (fun N : Finset Nat => finiteHensonTypeRank 4 Esrc N-1) h
      omega
    exact ⟨z,t,hz,hne,hZ,ht,hEq,hZLarge⟩

/-- If a family of new nodes extends old parents of a fixed level,
equality of two new nodes forces equality of their old parents. -/
theorem lowerPhysical_same_child_parent
    {d n : Nat} {E : Nat → Nat → Bool} (m : Nat)
    (u : Fin d → HensonOneType 4 E) (w : Fin n → HensonOneType 4 E)
    (pi : Fin n → Fin d) (hu : ∀ i, (u i).level = m)
    (hui : Function.Injective u) (hExt : ∀ i, u (pi i) ≤ w i)
    (i j : Fin n) (h : w i = w j) : pi i = pi j := by
  apply hui
  apply eq_of_level_neighbours
  · exact (hu _).trans (hu _).symm
  · ext x
    by_cases hx : x < m
    · have hi := (hExt i).2 x (by rw [hu (pi i)]; exact hx)
      have hj := (hExt j).2 x (by rw [hu (pi j)]; exact hx)
      rw [h] at hi
      exact hi.trans hj.symm
    · have hi : x ∉ (u (pi i)).neighbours := by
        intro hmem
        have hlt := (u (pi i)).below x hmem
        rw [hu (pi i)] at hlt
        exact hx hlt
      have hj : x ∉ (u (pi j)).neighbours := by
        intro hmem
        have hlt := (u (pi j)).below x hmem
        rw [hu (pi j)] at hlt
        exact hx hlt
      simp [hi,hj]

/-- Full simultaneous compatible split endpoint, with every other
live sort retained. No equality of raw and canonical mixed bounds
is assumed. The new label map may identify only pairs involving b;
in particular it includes the usual ordered duplication of one sort. -/
theorem lowerPhysical_compatible_front_split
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
    (pi : Fin n → Fin d) (b : Fin n)
    (hPi : ∀ i j, i ≠ b → j ≠ b → pi i = pi j → i = j) :
    ∃ H M : Nat, ∃ U : Fin n → HensonOneType 4 Esrc,
      ∃ V : Fin n → HensonOneType 4 Etgt,
      cutoff ≤ H ∧
      (∀ i, (U i).level = M ∧ u (pi i) ≤ U i) ∧
      (∀ i, (V i).level = H ∧ v (pi i) ≤ V i ∧
        rank (V i) = rank (U i) ∧
        RankLargeness.Large rank
          (sourceCodingFibre (E := Esrc) Etgt e (V i)) (rank (U i)) (U i)) ∧
      Function.Injective U ∧ Function.Injective V ∧
      rank (V b) = min (rank (u (pi b))) 1 ∧
      (∀ i, i ≠ b → rank (V i) = rank (u (pi i))) ∧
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
  obtain ⟨z,t,hz,hne,hZ,ht,hEq,hZLarge⟩ :=
    lowerPhysical_compatible_private_daughter cutoff Esrc Etgt hSrcAvoid hDense
      hAvoid e he hInduced (u (pi b)) (v (pi b)) (hRank _) (hLarge _)
  have hmZ : m ≤ z.level := by
    have hh := hz.1
    rwa [hu] at hh
  let w (i : Fin n) : HensonOneType 4 Esrc :=
    if i = b then z else zeroPad (u (pi i)) z.level (by rw [hu]; exact hmZ)
  let t' (i : Fin n) : HensonOneType 4 Etgt :=
    if i = b then t else v (pi i)
  have hwb : w b = z := if_pos rfl
  have htb : t' b = t := if_pos rfl
  have hwOther (i : Fin n) (hi : i ≠ b) :
      w i = zeroPad (u (pi i)) z.level (by rw [hu]; exact hmZ) := if_neg hi
  have htOther (i : Fin n) (hi : i ≠ b) : t' i = v (pi i) := if_neg hi
  have hwLevel (i : Fin n) : (w i).level = z.level := by
    by_cases hi : i = b
    · subst i; rw [hwb]
    · rw [hwOther i hi] <;> rfl
  have hwExt (i : Fin n) : u (pi i) ≤ w i := by
    by_cases hi : i = b
    · subst i; rw [hwb]; exact hz
    · rw [hwOther i hi]; exact le_zeroPad _ _ _
  have htExt (i : Fin n) : v (pi i) ≤ t' i := by
    by_cases hi : i = b
    · subst i; rw [htb]; exact ht
    · rw [htOther i hi]
  have hwNeigh (i : Fin n) (hi : i ≠ b) :
      (w i).neighbours = (u (pi i)).neighbours := by
    rw [hwOther i hi] <;> rfl
  have hwInj : Function.Injective w := by
    intro i j hij
    have hp := lowerPhysical_same_child_parent m u w pi hu hui hwExt i j hij
    by_cases hi : i = b
    · subst i
      by_cases hj : j = b
      · exact hj.symm
      · exfalso
        have hN := congrArg (fun x : HensonOneType 4 Esrc => x.neighbours) hij
        rw [hwb,hwNeigh j hj,← hp] at hN
        exact hne hN
    · by_cases hj : j = b
      · subst j
        exfalso
        have hN := congrArg (fun x : HensonOneType 4 Esrc => x.neighbours) hij
        rw [hwNeigh i hi,hwb,hp] at hN
        exact hne hN.symm
      · exact hPi i j hi hj hp
  have hwRank (i : Fin n) : rank (t' i) = rank (w i) := by
    by_cases hi : i = b
    · subst i; rw [hwb,htb]; exact hEq
    · rw [hwOther i hi,htOther i hi,rank_zeroPad]; exact hRank (pi i)
  have hwLarge (i : Fin n) : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (t' i)) (rank (w i)) (w i) := by
    by_cases hi : i = b
    · subst i; rw [hwb,htb]; exact hZLarge
    · rw [htOther i hi,hwOther i hi,rank_zeroPad]
      exact RankLargeness.large_mono_cone rank
        (sourceCodingFibre (E := Esrc) Etgt e (v (pi i))) (rank (u (pi i)))
        (u (pi i)) (zeroPad (u (pi i)) z.level _) (le_zeroPad _ _ _) (hLarge _)
  have hClip : rank (w b)+1 = min (rank (u (pi b))+1) 2 := by
    rw [hwb,hZ]
    omega
  have hAge := lowerPhysical_private_split_age m z.level Esrc u w pi b
    hmZ hu hwLevel hwExt hwNeigh hClip
  obtain ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,hUS,hVS⟩ :=
    lowerPhysical_sync_checkpoint n z.level cutoff Esrc Etgt hAvoid e he hInduced
      w t' hwLevel hwInj hwRank hwLarge
  have hFinalRank (i : Fin n) : rank (V i) = rank (w i) :=
    (hV i).2.2.1.trans (hU i).2.2
  refine ⟨H,M,U,V,hCut,?_,?_,hUI,hVI,?_,?_,hUS.trans hAge,hVS.trans hAge⟩
  · intro i
    exact ⟨(hU i).1,(hwExt i).trans (hU i).2.1⟩
  · intro i
    exact ⟨(hV i).1,(htExt i).trans (hV i).2.1,(hV i).2.2⟩
  · rw [hFinalRank,hwb,hZ]
  · intro i hi
    rw [hFinalRank,hwOther i hi,rank_zeroPad]

end Kk
