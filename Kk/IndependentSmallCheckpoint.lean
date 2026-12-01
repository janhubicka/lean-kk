import Kk.IndependentSmallOrderedSplit
import Kk.IndependentSmallTransitionDictionary
import Kk.TrackFFullActualZeroCodeAgeStep
import Mathlib.Tactic

/-!
# Compatible checkpoints with previously coded independent vertices

The induction must remember the past *actual* coding originals.
A new front inherits their zeros under any parent-map refinement.
The code step retains the source and target survivor ages, the
true target coding node and the complete pre/post chronology.
-/

namespace Kk
open HensonOneType

def independentPast (Esrc Etgt : Nat → Nat → Bool)
    (e : Nat → Nat) (past : Finset Nat) : Prop :=
  ∀ p ∈ past, ∀ q ∈ past, p ≠ q →
    Esrc p q = false ∧ Etgt (e p) (e q) = false

def independentPastZeros {d : Nat} {Esrc Etgt : Nat → Nat → Bool}
    (e : Nat → Nat) (past : Finset Nat)
    (u : Fin d → HensonOneType 4 Esrc)
    (v : Fin d → HensonOneType 4 Etgt) : Prop :=
  ∀ p ∈ past, ∀ i, p < (u i).level ∧ e p < (v i).level ∧
    p ∉ (u i).neighbours ∧ e p ∉ (v i).neighbours

structure IndependentCheckpoint (Esrc Etgt : Nat → Nat → Bool)
    (e : Nat → Nat) (d : Nat) (past : Finset Nat) where
  ms : Nat
  mt : Nat
  src : Fin d → HensonOneType 4 Esrc
  tgt : Fin d → HensonOneType 4 Etgt
  srcLevel : ∀ i, (src i).level = ms
  tgtLevel : ∀ i, (tgt i).level = mt
  srcInj : Function.Injective src
  tgtInj : Function.Injective tgt
  ranks : ∀ i, rank (tgt i) = rank (src i)
  large : ∀ i, RankLargeness.Large rank
    (sourceCodingFibre (E := Esrc) Etgt e (tgt i)) (rank (src i)) (src i)
  sameAge : lowerPhysical_readAge src ms = lowerPhysical_readAge tgt mt
  sorted : IsTargetLexSorted d 4 Etgt tgt
  pastIndependent : independentPast Esrc Etgt e past
  pastZeros : independentPastZeros e past src tgt

/-- All previously chosen independent coding originals stay zero
under a coordinatewise extension, including a noninjective split. -/
theorem independentPastZeros_refine
    {d n : Nat} {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat}
    {past : Finset Nat}
    (u : Fin d → HensonOneType 4 Esrc) (v : Fin d → HensonOneType 4 Etgt)
    (w : Fin n → HensonOneType 4 Esrc) (t : Fin n → HensonOneType 4 Etgt)
    (pi : Fin n → Fin d)
    (hPast : independentPastZeros e past u v)
    (hU : ∀ i, u (pi i) ≤ w i) (hV : ∀ i, v (pi i) ≤ t i) :
    independentPastZeros e past w t := by
  intro p hp i
  obtain ⟨hs,ht,hzs,hzt⟩ := hPast p hp (pi i)
  exact ⟨hs.trans_le (hU i).1,ht.trans_le (hV i).1,
    fun h => hzs (((hU i).2 p hs).mpr h),
    fun h => hzt (((hV i).2 (e p) ht).mpr h)⟩

theorem independentPast_insert
    {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat} {past : Finset Nat}
    (x : Nat) (hOld : independentPast Esrc Etgt e past)
    (hNew : ∀ p ∈ past, Esrc p x = false ∧ Esrc x p = false ∧
      Etgt (e p) (e x) = false ∧ Etgt (e x) (e p) = false) :
    independentPast Esrc Etgt e (insert x past) := by
  intro p hp q hq hne
  rcases Finset.mem_insert.mp hp with hpEq | hpOld
  · subst p
    rcases Finset.mem_insert.mp hq with hqEq | hqOld
    · exact False.elim (hne hqEq.symm)
    · exact ⟨(hNew q hqOld).2.1,(hNew q hqOld).2.2.2⟩
  · rcases Finset.mem_insert.mp hq with hqEq | hqOld
    · subst q
      exact ⟨(hNew p hpOld).1,(hNew p hpOld).2.2.1⟩
    · exact hOld p hpOld q hqOld hne

/-- At the next code, the old finite table erasure criterion supplies
the actual graph-age erasure equations required by the geometric proof. -/
theorem independentSmall_codeReady_erasure
    (d : Nat) (F : IntegerGraphSupport d 4 → Nat) (j : Fin d)
    (h : IndependentSmall.RealCodeReady d F j)
    (T S : IntegerGraphSupport d 4) (hj : j ∈ T.1)
    (hs : S.1 = T.1.erase j) : F T = F S := by
  classical
  have hn : j ∉ S.1 := by rw [hs]; simp
  have hi : T.1 = insert j S.1 := by
    rw [hs,Finset.insert_erase hj]
  exact h.2 S T hn hi

/-- Chronological readout equality when an actual code bit is zero
on every remaining branch. -/
theorem lowerPhysical_readAge_zero_cut
    {d : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (c : Nat)
    (hz : ∀ i, c ∉ (w i).neighbours) :
    lowerPhysical_readAge w (c+1) = lowerPhysical_readAge w c := by
  classical
  unfold lowerPhysical_readAge trackFPhysicalFrontCanonicalAge
  apply congrArg (integerGraphAgeCanonical d 4)
  funext T
  have hPool : trackFCommonNeighbourPool d (c+1)
      (fun i => (w i).neighbours) T.1 =
      trackFCommonNeighbourPool d c (fun i => (w i).neighbours) T.1 := by
    ext x
    simp only [trackFCommonNeighbourPool,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hx,hAll⟩
      obtain ⟨i,hi⟩ := T.2.1
      have hne : x ≠ c := fun he => hz i (he ▸ hAll i hi)
      exact ⟨by omega,hAll⟩
    · rintro ⟨hx,hAll⟩
      exact ⟨by omega,hAll⟩
  unfold trackFCommonRawAge
  rw [hPool]

/-- Full independent coding step, allowing arbitrary finite past.
The new checkpoint retains exactly the old restricted age and
preserves the full set of past nonedges. Both chronological
intervals and the genuine target code are output data. -/
theorem independentCheckpoint_code
    {d : Nat} {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat}
    {past : Finset Nat}
    (C : IndependentCheckpoint Esrc Etgt e (d+1) past)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (j : Fin (d+1))
    (hReady : IndependentSmall.RealCodeReady (d+1)
      (lowerPhysical_readAge C.tgt C.mt) j) :
    ∃ x : HensonOneType 4 Esrc,
    ∃ pre : Fin (d+1) → HensonOneType 4 Etgt,
    ∃ D : IndependentCheckpoint Esrc Etgt e d (insert x.level past),
      C.src j ≤ x ∧ x ∈ sourceCodingFibre (E := Esrc) Etgt e (C.tgt j) ∧
      x.level ∉ past ∧ C.mt ≤ e x.level ∧ e x.level < D.mt ∧
      (∀ i, (pre i).level = e x.level ∧ C.tgt i ≤ pre i) ∧
      IsCodingNode (pre j) ∧ Function.Injective pre ∧
      (∀ i, C.src (Fin.succAboveEmb j i) ≤ D.src i ∧
        pre (Fin.succAboveEmb j i) ≤ D.tgt i) ∧
      lowerPhysical_readAge D.src D.ms =
        (fun T => lowerPhysical_readAge C.src C.ms
          (integerGraphSupportImage (Fin.succAboveEmb j) T)) ∧
      (∀ k, C.mt ≤ k → k ≤ e x.level →
        lowerPhysical_readAge pre k = lowerPhysical_readAge C.tgt C.mt) ∧
      (∀ k, e x.level+1 ≤ k → k ≤ D.mt →
        lowerPhysical_readAge D.tgt k = lowerPhysical_readAge D.tgt D.mt) := by
  classical
  let f : Fin d ↪ Fin (d+1) := Fin.succAboveEmb j
  have hTOne := hReady.1
  have hTrank := lowerPhysical_singleton_rank (d+1) C.mt Etgt C.tgt C.tgtLevel j
  change lowerPhysical_readAge C.tgt C.mt
    (trackFSingletonSupport (d+1) 4 j (by decide)) = rank (C.tgt j)+1 at hTrank
  have hZeroT : rank (C.tgt j) = 0 := by rw [hTOne] at hTrank; omega
  have hZeroS : rank (C.src j) = 0 := (C.ranks j).symm.trans hZeroT
  have hL : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (C.tgt j)) 0 (C.src j) := by
    simpa only [hZeroS] using C.large j
  obtain ⟨x,hX,hFibre,hRankX,hCut,hPast⟩ :=
    sourceCodingFibre_rank_zero_independent_code 4 C.mt Esrc Etgt e he hInduced
      (C.tgt j) (C.src j) hZeroS hL past
      (fun p hp _ => (C.pastZeros p hp j).2.2.1)
  have hmsx : C.ms ≤ x.level := by simpa only [C.srcLevel j] using hX.1
  have hmtx : C.mt ≤ e x.level := by omega
  let uS : Fin d → HensonOneType 4 Esrc := fun i => C.src (f i)
  let vS : Fin d → HensonOneType 4 Etgt := fun i => C.tgt (f i)
  obtain ⟨H,M,w,t,_hH,hcH,hW,hT,hTI,hRaw,hTests⟩ :=
    k4_survivor_sync_after_zero_code d C.ms x.level C.mt hmsx
      Esrc Etgt hAvoid e he hInduced uS vS
      (fun i => C.srcLevel (f i)) (C.srcInj.comp f.injective)
      (fun i => C.ranks (f i)) (fun i => C.large (f i))
  have hWAge : lowerPhysical_readAge w M = lowerPhysical_readAge uS C.ms := by
    unfold lowerPhysical_readAge trackFPhysicalFrontCanonicalAge
    apply congrArg (integerGraphAgeCanonical d 4)
    funext T
    exact (hRaw T.1 T.2.1).symm
  have hTAge : lowerPhysical_readAge t H = lowerPhysical_readAge uS C.ms :=
    (trackFPhysical_numeric_age_eq_of_full_K4_tests d C.ms H Esrc Etgt uS t
      (fun i => C.srcLevel (f i)) (fun i => (hT i).2.1) hTests).symm
  have hOldSurv : lowerPhysical_readAge uS C.ms = lowerPhysical_readAge vS C.mt := by
    unfold uS vS
    rw [lowerPhysical_readAge_map C.src C.ms f,lowerPhysical_readAge_map C.tgt C.mt f,
      C.sameAge]
  have hTLevel (i : Fin d) : (t i).level = H := (hT i).2.1
  have hTZero (i : Fin d) : e x.level ∉ (t i).neighbours := (hT i).2.2.2.2
  obtain ⟨pre,hP,hPI,hPR,hPC,hPL,_hPA,_hPAle,_hPOne⟩ :=
    k4_precode_from_genuine_surviving_target_front
      d C.mt H Esrc Etgt hAvoid e C.tgt t C.tgtLevel C.tgtInj
      j x hFibre hZeroT hTLevel hcH (fun i => (hT i).1) hTZero
  have hPreAge : lowerPhysical_readAge pre (e x.level) =
      lowerPhysical_readAge C.tgt C.mt :=
    k4ActualPrecode_full_age_eq_of_genuine_survivor_endpoints
      d C.mt (e x.level) H Etgt j hmtx hcH.le C.tgt pre t C.tgtLevel
      (fun i => (hP i).1) hTLevel (fun i => (hP i).2)
      (fun i => (hPL i).1) ((hTAge.trans hOldSurv).symm)
      hZeroT hPR (fun T hj S hs =>
        independentSmall_codeReady_erasure (d+1) _ j hReady T S hj hs)
  have hOldZeros : independentPastZeros e past w t :=
    independentPastZeros_refine C.src C.tgt w t f C.pastZeros
      (fun i => (hW i).2.1) (fun i => (hT i).1)
  have hNewZeros : independentPastZeros e (insert x.level past) w t := by
    intro p hp i
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨(hW i).2.2.2.1,by rw [hTLevel i]; exact hcH,
        (hW i).2.2.2.2,hTZero i⟩
    · exact hOldZeros p hp i
  let D : IndependentCheckpoint Esrc Etgt e d (insert x.level past) :=
    { ms := M, mt := H, src := w, tgt := t
      srcLevel := fun i => (hW i).1
      tgtLevel := hTLevel
      srcInj := lowerPhysical_front_injective_of_extension C.ms uS w
        (fun i => C.srcLevel (f i)) (C.srcInj.comp f.injective)
        (fun i => (hW i).2.1)
      tgtInj := hTI
      ranks := fun i => (hT i).2.2.1.trans (hW i).2.2.1.symm
      large := fun i => (hT i).2.2.2.1
      sameAge := hWAge.trans hTAge.symm
      sorted := targetLexSorted_survivors_of_extensions d 4 Etgt j C.tgt t
        C.sorted (fun i => (hT i).1)
      pastIndependent := independentPast_insert x.level C.pastIndependent
        (fun p hp => (hPast p hp).2)
      pastZeros := hNewZeros }
  have hxNot : x.level ∉ past := fun h => (Nat.lt_irrefl _) (hPast _ h).1
  refine ⟨x,pre,D,hX,hFibre,hxNot,hmtx,hcH,hP,hPC,hPI,
    (fun i => ⟨(hW i).2.1,(hPL i).1⟩),?_,?_,?_⟩
  · change lowerPhysical_readAge w M = _
    rw [hWAge]
    exact lowerPhysical_readAge_map C.src C.ms f
  · intro k hmk hk
    have hStart := lowerPhysical_readAge_extension C.tgt pre
      (fun i => (hP i).2) C.mt (fun i => by rw [C.tgtLevel])
    have ha := lowerPhysical_readAge_antitone pre C.mt k hmk
    have hb := lowerPhysical_readAge_antitone pre k (e x.level) hk
    rw [hStart] at ha
    rw [hPreAge] at hb
    funext T
    exact le_antisymm (ha T) (hb T)
  · intro k hk hkH
    have hPreRead : lowerPhysical_readAge t (e x.level) =
        lowerPhysical_readAge (fun i => pre (f i)) (e x.level) :=
      lowerPhysical_readAge_extension _ t (fun i => (hPL i).1) _
        (fun i => by rw [(hP (f i)).1])
    have hPostEq : lowerPhysical_readAge t (e x.level+1) = lowerPhysical_readAge t H := by
      rw [lowerPhysical_readAge_zero_cut t (e x.level) hTZero,hPreRead,
        lowerPhysical_readAge_map pre (e x.level) f,hPreAge,hTAge,hOldSurv]
      exact (lowerPhysical_readAge_map C.tgt C.mt f).symm
    have ha := lowerPhysical_readAge_antitone t (e x.level+1) k hk
    have hb := lowerPhysical_readAge_antitone t k H hkH
    rw [hPostEq] at ha
    funext T
    exact le_antisymm (ha T) (hb T)

end Kk
