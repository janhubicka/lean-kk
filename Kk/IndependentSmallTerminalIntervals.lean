import Kk.IndependentSmallTerminalCutGeometry
import Mathlib.Tactic

/-! Exact scans of actual independent checkpoint intervals. The endpoint
is occupied by future terminals; no observation-word equality is assumed. -/

namespace Kk
open HensonOneType IndependentSmall

theorem scanObservations_interval_append (f : Nat → Option Observation)
    (l m r : Nat) (hlm : l ≤ m) (hmr : m ≤ r) :
    scanObservations f l (r-l) =
      scanObservations f l (m-l) ++ scanObservations f m (r-m) := by
  have h : r-l = (m-l)+(r-m) := by omega
  rw [h,scanObservations_append,show l+(m-l) = m by omega]

theorem terminalEvent_cut_neutral {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (w : Fin d → HensonOneType 4 E)
    (k : Nat) (hk : ∀ i, k ≤ (w i).level)
    (hk' : ∀ i, k+1 ≤ (w i).level)
    (hF : terminalFrontAt A k (terminalCutFront w k hk))
    (hG : terminalFrontAt A (k+1) (terminalCutFront w (k+1) hk'))
    (hAge : lowerPhysical_readAge w k = lowerPhysical_readAge w (k+1)) :
    terminalEvent A k = none := by
  apply terminalEvent_neutral A k _ _ hF hG rfl
  simp only [terminalCutFront_age,hAge]

/-- At the single genuine cover, the full age tables differ. -/
theorem terminalScan_cover {d : Nat}
    {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat} {past : Finset Nat}
    (C D : IndependentCheckpoint Esrc Etgt e d past)
    (A : Finset (HensonOneType 4 Etgt)) (hd : d ≤ 3) (c : Nat)
    (hExt : ∀ i, C.tgt i ≤ D.tgt i)
    (hcL : C.mt ≤ c) (hcR : c < D.mt)
    (hDesc : TerminalDescends A D.tgt)
    (hOnly : ∀ k, C.mt ≤ k → k < D.mt →
      (lowerPhysical_readAge D.tgt (k+1) ≠ lowerPhysical_readAge D.tgt k ↔ k = c)) :
    scanObservations (terminalEvent A) C.mt (D.mt-C.mt) =
      [⟨.cover,d,encodeAge d (lowerPhysical_readAge D.tgt (c+1))⟩] := by
  have hAt (k : Nat) (hl : C.mt ≤ k) (hr : k ≤ D.mt) :
      terminalFrontAt A k
        (terminalCutFront D.tgt k (fun i => by rw [D.tgtLevel i]; exact hr)) :=
    terminalFrontAt_cut_interval A C.tgt D.tgt C.mt k hl
      (fun i => by rw [D.tgtLevel i]; exact hr) C.tgtLevel C.sorted hExt hDesc
  apply scanObservations_one _ _ _ c _ hcL (by omega)
  · let F := terminalCutFront D.tgt c (fun i => by rw [D.tgtLevel i]; omega)
    let G := terminalCutFront D.tgt (c+1) (fun i => by rw [D.tgtLevel i]; omega)
    have hF : terminalFrontAt A c F := hAt c hcL hcR.le
    have hG : terminalFrontAt A (c+1) G := hAt (c+1) (by omega) (by omega)
    have hAge : frontAgeTable F c ≠ frontAgeTable G (c+1) := by
      intro hEq
      have hFa : frontAgeTable F c = encodeAge d (lowerPhysical_readAge D.tgt c) :=
        terminalCutFront_age D.tgt c _
      have hGa : frontAgeTable G (c+1) = encodeAge d (lowerPhysical_readAge D.tgt (c+1)) :=
        terminalCutFront_age D.tgt (c+1) _
      rw [hFa,hGa] at hEq
      have hh := congrArg (readAge d) hEq
      simp only [readAge_encodeAge d hd] at hh
      exact ((hOnly c hcL hcR).mpr rfl) hh.symm
    have hGa : frontAgeTable G (c+1) = encodeAge d (lowerPhysical_readAge D.tgt (c+1)) :=
      terminalCutFront_age D.tgt (c+1) _
    simpa only [hGa] using terminalEvent_cover A c F G hF hG rfl hAge
  · intro k hk hkR hne
    have hr : k < D.mt := by omega
    have hAge : lowerPhysical_readAge D.tgt k =
        lowerPhysical_readAge D.tgt (k+1) := by
      by_contra hn
      exact hne ((hOnly k hk hr).mp (Ne.symm hn))
    exact terminalEvent_cut_neutral A D.tgt k _ _
      (hAt k hk hr.le) (hAt (k+1) (by omega) (by omega)) hAge

/-- At the true first disagreement the duplicated parent label
is recovered, not merely the increase in width. -/
theorem terminalScan_split {d : Nat}
    {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat} {past : Finset Nat}
    (C : IndependentCheckpoint Esrc Etgt e d past)
    (D : IndependentCheckpoint Esrc Etgt e (d+1) past)
    (A : Finset (HensonOneType 4 Etgt)) (hd : d+1 ≤ 3) (j : Fin d) (c : Nat)
    (hExt : ∀ i, C.tgt (collapseSort d j i) ≤ D.tgt i)
    (hcL : C.mt ≤ c) (hcR : c < D.mt)
    (hAgree : ∀ x, x < c →
      (x ∈ (D.tgt (negativeDaughter d j)).neighbours ↔
       x ∈ (D.tgt (positiveDaughter d j)).neighbours))
    (hNeg : c ∉ (D.tgt (negativeDaughter d j)).neighbours)
    (hPos : c ∈ (D.tgt (positiveDaughter d j)).neighbours)
    (hBefore : ∀ k, C.mt ≤ k → k ≤ c →
      lowerPhysical_readAge
        (fun i => D.tgt (Fin.succAboveEmb (positiveDaughter d j) i)) k =
          lowerPhysical_readAge C.tgt C.mt)
    (hAfter : ∀ k, c+1 ≤ k → k ≤ D.mt →
      lowerPhysical_readAge D.tgt k = lowerPhysical_readAge D.src D.ms)
    (hDesc : TerminalDescends A D.tgt) :
    scanObservations (terminalEvent A) C.mt (D.mt-C.mt) =
      [⟨.split j.val,d+1,encodeAge (d+1) (lowerPhysical_readAge D.src D.ms)⟩] := by
  let u : Fin d → HensonOneType 4 Etgt :=
    fun i => D.tgt (Fin.succAboveEmb (positiveDaughter d j) i)
  have hAtBefore (k : Nat) (hl : C.mt ≤ k) (hr : k ≤ c) :
      terminalFrontAt A k (terminalCutFront u k (fun i => by
        change k ≤ (D.tgt (Fin.succAboveEmb (positiveDaughter d j) i)).level
        rw [D.tgtLevel]; omega)) :=
    terminalFrontAt_split_before A hd j C.tgt D.tgt C.mt k c hl hr
      C.tgtLevel (fun i => by rw [D.tgtLevel i]; omega)
      C.sorted hExt hAgree hDesc
  have hAtAfter (k : Nat) (hl : c < k) (hr : k ≤ D.mt) :
      terminalFrontAt A k (terminalCutFront D.tgt k (fun i => by
        rw [D.tgtLevel i]; exact hr)) :=
    terminalFrontAt_split_after A hd j C.tgt D.tgt C.mt k c
      (by omega) hl C.tgtLevel (fun i => by rw [D.tgtLevel i]; exact hr)
      C.sorted hExt hAgree hNeg hPos hDesc
  apply scanObservations_one _ _ _ c _ hcL (by omega)
  · let F := terminalCutFront u c (fun i => by
      change c ≤ (D.tgt (Fin.succAboveEmb (positiveDaughter d j) i)).level
      rw [D.tgtLevel]; omega)
    let G := terminalCutFront D.tgt (c+1) (fun i => by rw [D.tgtLevel i]; omega)
    have hF : terminalFrontAt A c F := hAtBefore c hcL le_rfl
    have hG : terminalFrontAt A (c+1) G := hAtAfter (c+1) (by omega) (by omega)
    have hParent : ∀ i, F.nodes (collapseSort d j i) ≤ G.nodes i :=
      terminalCutFront_split_parent_ext hd j D.tgt c
        (fun i => by rw [D.tgtLevel i]; omega) hAgree
    have hLabel := terminalSplitLabel_duplicated c hd j F.nodes G.nodes
      hF.1 hF.2.1 hParent
    have hGa : frontAgeTable G (c+1) = encodeAge (d+1) (lowerPhysical_readAge D.src D.ms) :=
      (terminalCutFront_age D.tgt (c+1) _).trans
        (congrArg (encodeAge (d+1)) (hAfter (c+1) le_rfl (by omega)))
    simpa only [hGa] using terminalEvent_split A c F G j.val hF hG rfl hLabel.1 hLabel.2
  · intro k hk hkR hne
    have hr : k < D.mt := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hAge : lowerPhysical_readAge u k = lowerPhysical_readAge u (k+1) :=
        (hBefore k hk hlt.le).trans (hBefore (k+1) (by omega) (by omega)).symm
      exact terminalEvent_cut_neutral A u k _ _
        (hAtBefore k hk hlt.le) (hAtBefore (k+1) (by omega) (by omega)) hAge
    · have hAge : lowerPhysical_readAge D.tgt k = lowerPhysical_readAge D.tgt (k+1) :=
        (hAfter k (by omega) hr.le).trans (hAfter (k+1) (by omega) (by omega)).symm
      exact terminalEvent_cut_neutral A D.tgt k _ _
        (hAtAfter k hgt hr.le) (hAtAfter (k+1) (by omega) (by omega)) hAge

theorem terminalFrontAt_insert_earlier {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (x : HensonOneType 4 E)
    (k : Nat) (hx : x.level < k) (F : TerminalFront E) :
    terminalFrontAt (by classical exact insert x A) k F ↔ terminalFrontAt A k F := by
  classical
  have hFilter : (insert x A).filter (fun y => k ≤ y.level) =
      A.filter (fun y => k ≤ y.level) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨he | hm,hL⟩
      · subst y
        omega
      · exact ⟨hm,hL⟩
    · rintro ⟨hm,hL⟩
      exact ⟨Or.inr hm,hL⟩
  unfold terminalFrontAt
  rw [hFilter]

/-- At a code, every future terminal is strictly later. Inserting the
actual coded node occupies the missing precode branch. -/
theorem terminalScan_code {d : Nat}
    {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat} {past : Finset Nat}
    (C : IndependentCheckpoint Esrc Etgt e (d+1) past)
    (x : HensonOneType 4 Esrc)
    (D : IndependentCheckpoint Esrc Etgt e d (insert x.level past))
    (A : Finset (HensonOneType 4 Etgt))
    (pre : Fin (d+1) → HensonOneType 4 Etgt) (j : Fin (d+1))
    (hcL : C.mt ≤ e x.level) (hcR : e x.level < D.mt)
    (hPre : ∀ i, (pre i).level = e x.level ∧ C.tgt i ≤ pre i)
    (hExt : ∀ i, pre (Fin.succAboveEmb j i) ≤ D.tgt i)
    (hBefore : ∀ k, C.mt ≤ k → k ≤ e x.level →
      lowerPhysical_readAge pre k = lowerPhysical_readAge C.tgt C.mt)
    (hAfter : ∀ k, e x.level+1 ≤ k → k ≤ D.mt →
      lowerPhysical_readAge D.tgt k = lowerPhysical_readAge D.tgt D.mt)
    (hDesc : TerminalDescends A D.tgt) :
    scanObservations (terminalEvent (by classical exact insert (pre j) A))
      C.mt (D.mt-C.mt) =
      [⟨.code j.val,d,encodeAge d (lowerPhysical_readAge D.tgt D.mt)⟩] := by
  classical
  let c := e x.level
  let B := insert (pre j) A
  have hDescPre : TerminalDescends B pre :=
    terminalDescends_insert_code A pre D.tgt j hExt hDesc
  have hAtBefore (k : Nat) (hl : C.mt ≤ k) (hr : k ≤ c) :
      terminalFrontAt B k (terminalCutFront pre k (fun i => by
        rw [(hPre i).1]; exact hr)) :=
    terminalFrontAt_cut_interval B C.tgt pre C.mt k hl
      (fun i => by rw [(hPre i).1]; exact hr) C.tgtLevel C.sorted
      (fun i => (hPre i).2) hDescPre
  have hAtAfter (k : Nat) (hl : c < k) (hr : k ≤ D.mt) :
      terminalFrontAt A k (terminalCutFront D.tgt k (fun i => by
        rw [D.tgtLevel i]; exact hr)) := by
    apply terminalFrontAt_cut_sorted A D.tgt k _ _ hDesc
    apply targetLexSorted_survivors_of_extensions d 4 Etgt j C.tgt _ C.sorted
    intro i
    exact le_restrictPrefix_of_le _ _ ((hPre (Fin.succAboveEmb j i)).2.trans (hExt i))
      k (by rw [C.tgtLevel]; omega) (by rw [D.tgtLevel]; exact hr)
  change scanObservations (terminalEvent B) C.mt (D.mt-C.mt) = _
  apply scanObservations_one _ _ _ c _ hcL (by omega)
  · let F : TerminalFront Etgt := ⟨d+1,pre⟩
    let G := terminalCutFront D.tgt (c+1) (fun i => by rw [D.tgtLevel i]; omega)
    have hF : terminalFrontAt B c F :=
      terminalFrontAt_of_descends B c F (fun i => (hPre i).1)
        (targetLexSorted_of_extensions (d+1) 4 Etgt C.tgt pre C.sorted
          (fun i => (hPre i).2)) hDescPre
    have hG : terminalFrontAt B (c+1) G :=
      (terminalFrontAt_insert_earlier A (pre j) (c+1)
        (by rw [(hPre j).1]; omega) G).mpr (hAtAfter (c+1) (by omega) (by omega))
    have hOnly : ∀ y ∈ B, y.level = c → y = pre j := by
      intro y hy hLevel
      change y ∈ insert (pre j) A at hy
      rcases Finset.mem_insert.mp hy with he | hm
      · exact he
      · have hh := terminalDescends_level A D.tgt D.mt D.tgtLevel hDesc y hm
        omega
    have hLabel := terminalCodeLabel_unique_terminal B c pre j
      (fun i => (hPre i).1) hF.2.1 (Finset.mem_insert_self _ _) hOnly
    have hGa : frontAgeTable G (c+1) = encodeAge d (lowerPhysical_readAge D.tgt D.mt) :=
      (terminalCutFront_age D.tgt (c+1) _).trans
        (congrArg (encodeAge d) (hAfter (c+1) le_rfl (by omega)))
    simpa only [hGa] using terminalEvent_code B c F G j.val hF hG rfl hLabel.1 hLabel.2
  · intro k hk hkR hne
    have hr : k < D.mt := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hAge : lowerPhysical_readAge pre k = lowerPhysical_readAge pre (k+1) :=
        (hBefore k hk hlt.le).trans (hBefore (k+1) (by omega) (by omega)).symm
      exact terminalEvent_cut_neutral B pre k _ _
        (hAtBefore k hk hlt.le) (hAtBefore (k+1) (by omega) (by omega)) hAge
    · have hAge : lowerPhysical_readAge D.tgt k = lowerPhysical_readAge D.tgt (k+1) :=
        (hAfter k (by omega) hr.le).trans (hAfter (k+1) (by omega) (by omega)).symm
      change terminalEvent (insert (pre j) A) k = none
      rw [terminalEvent_insert_earlier A (pre j) k (by rw [(hPre j).1]; exact hgt)]
      exact terminalEvent_cut_neutral A D.tgt k _ _
        (hAtAfter k hgt hr.le) (hAtAfter (k+1) (by omega) (by omega)) hAge

/-- After all terminals, empty fronts yield only neutral observations. -/
theorem terminalEvent_after_all {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (hPast : ∀ x ∈ A, x.level < k) : terminalEvent A k = none := by
  classical
  let F : TerminalFront E := ⟨0,Fin.elim0⟩
  have hAt (l : Nat) (hl : k ≤ l) : terminalFrontAt A l F := by
    have hf : A.filter (fun x => l ≤ x.level) = ∅ := by
      ext x
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      rintro ⟨hx,hL⟩
      have hh := hPast x hx
      omega
    unfold terminalFrontAt
    rw [hf]
    refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      ?_,terminalDescends_empty F.nodes⟩
    intro i
    exact Fin.elim0 i
  apply terminalEvent_neutral A k F F (hAt k le_rfl) (hAt (k+1) (by omega)) rfl
  rfl

theorem terminalScan_extend {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (l H H' : Nat)
    (hl : l ≤ H) (hH : H ≤ H') (hPast : ∀ x ∈ A, x.level < H) :
    scanObservations (terminalEvent A) l (H'-l) =
      scanObservations (terminalEvent A) l (H-l) := by
  rw [scanObservations_interval_append _ l H H' hl hH]
  have hEmpty : scanObservations (terminalEvent A) H (H'-H) = [] :=
    scanObservations_none _ _ _ (fun k hk _ =>
      terminalEvent_after_all A k (fun x hx => (hPast x hx).trans_le hk))
  rw [hEmpty,List.append_nil]

theorem terminalScan_root_eq_word {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (H : Nat)
    (hPast : ∀ x ∈ A, x.level < H) :
    scanObservations (terminalEvent A) 0 H = terminalObservationWord A := by
  let m := A.sup (fun x => x.level)+1
  have hm : ∀ x ∈ A, x.level < m := by
    intro x hx
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun x => x.level) hx)
  change scanObservations (terminalEvent A) 0 H =
    scanObservations (terminalEvent A) 0 m
  rcases Nat.le_total H m with h | h
  · simpa only [Nat.sub_zero] using (terminalScan_extend A 0 H m (Nat.zero_le _) h hPast).symm
  · simpa only [Nat.sub_zero] using terminalScan_extend A 0 m H (Nat.zero_le _) h hm

end Kk
