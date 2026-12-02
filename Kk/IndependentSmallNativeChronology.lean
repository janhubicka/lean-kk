import Kk.IndependentSmallNativeFront
import Kk.IndependentSmallNativeTransitions
import Kk.IndependentSmallUpperSources

/-!
# Front checkpoints in the actual native chronology

The live set is determined by the actual chronological coding events.
At every cut the state consists of the occupied ordered classes, the
number of unused splits (live terminals minus occupied classes), and
the complete selected age. We use the actual event certificates to
transport these checkpoints to the next cut.
-/

namespace Kk
open IndependentSmall

namespace NativeIndependentTuple

variable {s0 : ResolvedBareStage 4 (resolvedEvenTail 0)} {q d : Nat}

def FrontAt (P : NativeIndependentTuple s0 q) (k : Nat)
    (F : NativeBranchFront q d) : Prop :=
  (∀ a, a ∈ F.active ↔ k ≤ resolvedFairCodingEvent s0 (P.indices a)) ∧
  F.Matches (resolvedFairEvent s0 k).edge (resolvedFairEvent s0 k).preOld
    (fun a => 2*P.indices a)

noncomputable def frontState (P : NativeIndependentTuple s0 q) (k : Nat)
    (F : NativeBranchFront q d) : State :=
  ⟨d,F.active.card-d,encodeAge d (nativePreAge s0 k (fun i => P.indices (F.rep i)))⟩

theorem FrontAt.live (P : NativeIndependentTuple s0 q) (k : Nat)
    (F : NativeBranchFront q d) (hF : P.FrontAt k F)
    (a : Fin q) (i : Fin d) (ha : F.label a = some i) :
    2*P.indices a ∈ resolvedEvenTail (resolvedFairEventLocation s0 k).1 :=
  resolvedFairEvent_original_live_le s0 k (P.indices a)
    ((hF.1 a).mp ((F.mem_active a).mpr ⟨i,ha⟩))

theorem FrontAt.rep_live (P : NativeIndependentTuple s0 q) (k : Nat)
    (F : NativeBranchFront q d) (hF : P.FrontAt k F) (i : Fin d) :
    k ≤ resolvedFairCodingEvent s0 (P.indices (F.rep i)) :=
  (hF.1 _).mp (F.rep_active i)

theorem FrontAt.aux_live_strict (P : NativeIndependentTuple s0 q) (k : Nat)
    (F : NativeBranchFront q d) (hF : P.FrontAt k F)
    (hAux : (resolvedFairEvent s0 k).kind ≠ .code)
    (a : Fin q) (ha : a ∈ F.active) :
    k < resolvedFairCodingEvent s0 (P.indices a) := by
  have hh := (hF.1 a).mp ha
  by_contra hn
  have he : k = resolvedFairCodingEvent s0 (P.indices a) := by omega
  apply hAux
  rw [he]
  exact (resolvedFairCodingEvent_spec s0 _).1

/-- At the next cut all surviving old columns are literally the
same columns in the enlarged actual pool. -/
theorem frontAt_next (P : NativeIndependentTuple s0 q) (hEmpty : s0.old = ∅)
    (k : Nat) (F : NativeBranchFront q d)
    (hActive : ∀ a, a ∈ F.active ↔ k < resolvedFairCodingEvent s0 (P.indices a))
    (hMatch : F.Matches (resolvedFairEvent s0 k).edge (resolvedFairEvent s0 k).postOld
      (fun a => 2*P.indices a)) :
    P.FrontAt (k+1) F := by
  constructor
  · intro a
    exact (hActive a).trans (by omega)
  · apply F.matches_transport hMatch
    intro a b i j ha hb
    have hLater (a : Fin q) (i : Fin d) (ha : F.label a = some i) :
        k < resolvedFairCodingEvent s0 (P.indices a) :=
      (hActive a).mp ((F.mem_active a).mpr ⟨i,ha⟩)
    have hOld := resolvedFairEvent_postOld_eq_next s0 hEmpty k
    have hCol (a : Fin q) (hl : k < resolvedFairCodingEvent s0 (P.indices a))
        (p : Nat) (hp : p ∈ (resolvedFairEvent s0 k).postOld) :
        (resolvedFairEvent s0 (k+1)).edge p (2*P.indices a) =
          (resolvedFairEvent s0 k).edge p (2*P.indices a) := by
      have hp' : p ∈ (resolvedFairEvent s0 (k+1)).postOld := by
        apply Finset.mem_union.mpr
        exact Or.inl (hOld ▸ hp)
      exact (resolvedFairEvent_agreement s0 (k+1) p _ (Or.inl hp')
        (Or.inr (resolvedFairEvent_original_live_le s0 (k+1) (P.indices a) hl))).symm.trans
        (resolvedFairEvent_agreement s0 k p _ (Or.inl hp)
          (Or.inr (resolvedFairEvent_later_original_live s0 k (P.indices a) hl)))
    constructor
    · intro he p hp
      have hm : p ∈ (resolvedFairEvent s0 k).postOld := hOld.symm ▸ hp
      rw [hCol a (hLater a i ha) p hm,hCol b (hLater b j hb) p hm]
      exact he p hm
    · intro he p hp
      have hm : p ∈ (resolvedFairEvent s0 (k+1)).preOld := hOld ▸ hp
      have hh := he p hm
      rwa [hCol a (hLater a i ha) p hp,hCol b (hLater b j hb) p hp] at hh

theorem frontAt_initial (P : NativeIndependentTuple s0 (q+1))
    (hEmpty : s0.old = ∅) :
    P.FrontAt 0 (NativeBranchFront.initial q) := by
  constructor
  · intro a
    rw [NativeBranchFront.initial_active]
    simp
  · have hP : (resolvedFairEvent s0 0).preOld = ∅ := by
      ext x
      simp [resolvedFairEvent_preOld_iff s0 hEmpty 0 x]
    rw [hP]
    exact NativeBranchFront.initial_matches q _ _

/-- A real split of a selected prefix gives the next actual
checkpoint and one exact outgoing split of the finite machine.
The split budget is derived from the occupied live set. -/
theorem frontAt_marker_split (P : NativeIndependentTuple s0 3) (hEmpty : s0.old = ∅)
    (k : Nat) (F : NativeBranchFront 3 d) (hF : P.FrontAt k F)
    (hk : (resolvedFairEvent s0 k).kind = .marker)
    (x : Nat) (hx : x ∈ (resolvedFairEvent s0 k).block)
    (j : Fin d) (a b : Fin 3)
    (ha : F.label a = some j) (hb : F.label b = some j)
    (hNeg : (resolvedFairEvent s0 k).edge x (2*P.indices a) = false)
    (hPos : (resolvedFairEvent s0 k).edge x (2*P.indices b) = true) :
    ∃ G : NativeBranchFront 3 (d+1),
      P.FrontAt (k+1) G ∧ G.active = F.active ∧
      (⟨.split j.val,P.frontState (k+1) G⟩ : Step) ∈ outgoing (P.frontState k F) ∧
      (∀ z t, G.label z = some t →
        F.label z = some (collapseSort d j t) ∧
        ((resolvedFairEvent s0 k).edge x (2*P.indices z) = true ↔
          t = positiveDaughter d j)) := by
  classical
  let e := resolvedFairEvent s0 k
  let cert := resolvedFairEvent_certificate s0 k
  let target := fun a => 2*P.indices a
  let bits := fun a => e.edge x (target a)
  have hLive := FrontAt.live P k F hF
  obtain ⟨hMixed,hOnly⟩ := cert.marker_front_split hk F target hF.2 hLive
    x hx j a b ha hb hNeg hPos
  have hCard : F.active.card ≤ 3 := by
    have hh := Finset.card_le_card (Finset.subset_univ F.active)
    simpa using hh
  have hd : d+1 ≤ 3 := by omega
  let hN : ∃ z, F.label z = some j ∧ bits z = false := ⟨a,ha,hNeg⟩
  let hP : ∃ z, F.label z = some j ∧ bits z = true := ⟨b,hb,hPos⟩
  let G := F.split hd j bits hOnly hN hP
  have hActive : G.active = F.active := F.split_active hd j bits hOnly hN hP
  have hAux : (resolvedFairEvent s0 k).kind ≠ .code := by rw [hk]; decide
  obtain ⟨hMatch,hOld,hBits⟩ := cert.front_split_matches F target hF.2 hLive
    hd x hx j hOnly hN hP
  have hG : P.FrontAt (k+1) G := by
    apply P.frontAt_next hEmpty k G _ hMatch
    intro z
    rw [hActive]
    exact ⟨FrontAt.aux_live_strict P k F hF hAux z,fun hz => (hF.1 z).mpr hz.le⟩
  have hAge := cert.independent_split_table hk hd
    (fun i => target (F.rep i)) (fun i => target (G.rep i))
    (fun i => hLive _ i (F.rep_label i)) j hOld hBits
  have hNext := nativePreAge_succ_eq_postAge s0 hEmpty k
    (fun i => P.indices (G.rep i)) (FrontAt.rep_live P (k+1) G hG)
  change encodeAge (d+1) (nativePostAge s0 k (fun i => P.indices (G.rep i))) =
    splitProfile d (encodeAge d (nativePreAge s0 k (fun i => P.indices (F.rep i)))) j.val at hAge
  have hRem : G.active.card-(d+1) = F.active.card-d-1 := by rw [hActive]; omega
  refine ⟨G,hG,hActive,?_,?_⟩
  · have hStep := outgoing_split_intro d (F.active.card-d)
      (encodeAge d (nativePreAge s0 k (fun i => P.indices (F.rep i)))) j (by omega)
    change (⟨.split j.val,⟨d+1,G.active.card-(d+1),
      encodeAge (d+1) (nativePreAge s0 (k+1) (fun i => P.indices (G.rep i)))⟩⟩ : Step) ∈
        outgoing (P.frontState k F)
    rw [hRem,hNext,hAge]
    exact hStep
  · intro z t ht
    exact F.split_parent_label hd j bits hOnly hN hP z t ht

/-- A cover records the minimal support that decreased and the actual block
column on every uncoded terminal, including terminals sharing a branch. -/
def FrontCover (P : NativeIndependentTuple s0 3) (k : Nat) (F : NativeBranchFront 3 d) : Prop :=
  let e := resolvedFairEvent s0 k
  let t := fun i => P.indices (F.rep i)
  let L := nativePostAge s0 k t
  let A := nativePreAge s0 k t
  ∃ U : Support d, L U < A U ∧
    (∀ V : Support d, V.1 ⊆ U.1 → V.1 ≠ U.1 → L V = A V) ∧
    e.block.length = 3 - L U ∧
    ∀ x ∈ e.block, ∀ a i, F.label a = some i →
      e.edge x (2*P.indices a) = decide (i ∈ U.1)

/-- Label transport at a native event. The retained data identifies the two
daughters of a split and the original terminal removed by a code. -/
inductive FrontEvent (P : NativeIndependentTuple s0 3) (k : Nat) :
    {d w : Nat} → NativeBranchFront 3 d → NativeBranchFront 3 w → Option Kind → Prop where
  | quiet {d : Nat} (F : NativeBranchFront 3 d) : FrontEvent P k F F none
  | cover {d : Nat} (F : NativeBranchFront 3 d) (desc : P.FrontCover k F) :
      FrontEvent P k F F (some .cover)
  | split {d : Nat} {F : NativeBranchFront 3 d} {G : NativeBranchFront 3 (d+1)}
      (j : Fin d) (marker : (resolvedFairEvent s0 k).kind = .marker)
      (x : Nat) (hx : x ∈ (resolvedFairEvent s0 k).block) (active : G.active = F.active)
      (labels : ∀ a i, G.label a = some i →
        F.label a = some (collapseSort d j i) ∧
        ((resolvedFairEvent s0 k).edge x (2*P.indices a) = true ↔ i = positiveDaughter d j)) :
      FrontEvent P k F G (some (.split j.val))
  | code {d : Nat} {F : NativeBranchFront 3 (d+1)} (a : Fin 3) (j : Fin (d+1))
      (time : k = resolvedFairCodingEvent s0 (P.indices a)) (label : F.label a = some j) :
      FrontEvent P k F (F.delete j) (some (.code j.val))

/-- An event which does not split any selected class and does not
code a selected terminal leaves the actual representatives fixed.
Its state stays fixed or follows one legal cover. -/
theorem frontAt_no_split_step (P : NativeIndependentTuple s0 3) (hEmpty : s0.old = ∅)
    (k : Nat) (F : NativeBranchFront 3 d) (hF : P.FrontAt k F)
    (hLater : ∀ a ∈ F.active, k < resolvedFairCodingEvent s0 (P.indices a))
    (hNo : ∀ a b i, F.label a = some i → F.label b = some i →
      ∀ p ∈ (resolvedFairEvent s0 k).block,
        (resolvedFairEvent s0 k).edge p (2*P.indices a) =
          (resolvedFairEvent s0 k).edge p (2*P.indices b)) :
    P.FrontAt (k+1) F ∧
      (P.frontState (k+1) F = P.frontState k F ∨
        (⟨.cover,P.frontState (k+1) F⟩ : Step) ∈ outgoing (P.frontState k F) ∧ P.FrontCover k F) := by
  classical
  let e := resolvedFairEvent s0 k
  let cert := resolvedFairEvent_certificate s0 k
  let target := fun i : Fin d => P.indices (F.rep i)
  have hG : P.FrontAt (k+1) F := by
    apply P.frontAt_next hEmpty k F _ (F.matches_post_no_split hF.2 hNo)
    intro a
    exact ⟨hLater a,fun hz => (hF.1 a).mpr hz.le⟩
  refine ⟨hG,?_⟩
  by_cases hEq : nativePreAge s0 (k+1) target = nativePreAge s0 k target
  · left
    change (⟨d,F.active.card-d,encodeAge d (nativePreAge s0 (k+1) target)⟩ : State) =
      ⟨d,F.active.card-d,encodeAge d (nativePreAge s0 k target)⟩
    rw [hEq]
  · right
    have hCode : e.kind ≠ .code := by
      intro hc
      exact hEq (nativeCode_neutral s0 hEmpty k hc target
        (fun i => hLater _ (F.rep_active i)))
    have hNext := nativePreAge_succ_eq_postAge s0 hEmpty k target
      (fun i => hLater _ (F.rep_active i))
    have hStrict : resolvedTargetAge e.edge 4 e.postOld (fun i => 2*target i) ≠
        resolvedTargetAge e.edge 4 e.preOld (fun i => 2*target i) := by
      intro he
      apply hEq
      exact hNext.trans he
    have hLive := FrontAt.live P k F hF
    obtain ⟨U,hCov,hDrop,hMin,hLen,hBits⟩ :=
      cert.independent_aux_descriptor hCode (fun i => 2*target i)
        (fun i => hLive _ i (F.rep_label i)) (F.representatives_distinct hF.2) hStrict
    have hd : d ≤ 3 := F.width_le_q
    have hdPos : 0 < d := by
      obtain ⟨i,_⟩ := U.2.1
      exact Nat.zero_lt_of_lt i.isLt
    have hMem := nativeCover_table_mem d hd (nativePreAge s0 k target)
      (nativePostAge s0 k target) hCov
    constructor
    · change (⟨.cover,⟨d,F.active.card-d,encodeAge d (nativePreAge s0 (k+1) target)⟩⟩ : Step) ∈
      outgoing ⟨d,F.active.card-d,encodeAge d (nativePreAge s0 k target)⟩
      rw [hNext]
      exact outgoing_cover_intro d _ _ _ hdPos hMem
    · refine ⟨U,hDrop,hMin,hLen,?_⟩
      intro x hx a i ha
      exact (hNo a (F.rep i) i ha (F.rep_label i) x hx).trans (hBits x hx i)

/-- Coding a selected terminal removes its unique occupied branch. The
remaining labels stay in order and the full age follows the machine's code step. -/
theorem frontAt_selected_code (P : NativeIndependentTuple s0 3) (hEmpty : s0.old = ∅)
    (k : Nat) (F : NativeBranchFront 3 (d+1)) (hF : P.FrontAt k F)
    (a : Fin 3) (hk : k = resolvedFairCodingEvent s0 (P.indices a)) :
    ∃ j : Fin (d+1), F.label a = some j ∧
      (F.delete j).active = F.active.erase a ∧ P.FrontAt (k+1) (F.delete j) ∧
      (⟨.code j.val,P.frontState (k+1) (F.delete j)⟩ : Step) ∈ outgoing (P.frontState k F) := by
  classical
  let e := resolvedFairEvent s0 k
  let cert := resolvedFairEvent_certificate s0 k
  let target := fun b : Fin 3 => 2 * P.indices b
  have haActive := (hF.1 a).mpr hk.le
  obtain ⟨j,ha⟩ := (F.mem_active a).mp haActive
  have hKind : e.kind = .code := by
    change (resolvedFairEvent s0 k).kind = .code
    rw [hk]
    exact (resolvedFairCodingEvent_spec s0 _).1
  have hLive := FrontAt.live P k F hF
  have hInj : Function.Injective target := by
    intro b c he
    apply P.indices_strictMono.injective
    change 2 * P.indices b = 2 * P.indices c at he
    omega
  have hr : target a = 2 * (resolvedFairEventLocation s0 k).1 := by
    rw [hk,resolvedFairCodingEvent_location]
  have hOnly := cert.front_code_singleton hKind F target hF.2 hLive hInj a j ha hr
  have hRep : F.rep j = a := hOnly _ (F.rep_label j)
  have hOther (i : Fin (d+1)) (hi : i ≠ j) : F.rep i ≠ a :=
    fun he => hi (F.rep_injective (he.trans hRep.symm))
  have hDel := F.delete_active j a ha hOnly
  have hTime := (resolvedFairCodingEvent_strictMono s0).injective.comp P.indices_strictMono.injective
  have hG : P.FrontAt (k+1) (F.delete j) := by
    apply P.frontAt_next hEmpty
    · intro b
      rw [hDel,Finset.mem_erase,hF.1 b]
      constructor
      · rintro ⟨hne,hle⟩
        exact lt_of_le_of_ne hle (fun he => hne (hTime (he.symm.trans hk)))
      · intro hlt
        exact ⟨fun he => (ne_of_lt hlt) (he ▸ hk),hlt.le⟩
    · exact F.delete_matches j (cert.front_no_split (by rw [hKind]; decide) F target hF.2 hLive)
  have hNonedge (i : Fin (d+1)) (hi : i ≠ j) :
      e.edge (target a) (target (F.rep i)) = false := by
    have hh := resolvedFairEvent_agreement s0 k _ _
      (Or.inr (hLive a j ha)) (Or.inr (hLive _ i (F.rep_label i)))
    exact hh.symm.trans ((resolvedFairEdge_even_eq s0 _ _).trans
      (P.nonedge _ (P.indices_mem a) _ (P.indices_mem _)
        (fun he => hOther i hi (P.indices_strictMono.injective he.symm))))
  obtain ⟨hReady,hAge⟩ := cert.independent_code_table hKind F.width_le_q
    (fun i => target (F.rep i)) (fun i => hLive _ i (F.rep_label i)) j
    (hRep ▸ hr) (fun i hi => hr ▸ hNonedge i hi)
    (fun i he => hOther _ (Fin.succAbove_ne j i) (hInj (he.trans hr.symm)))
  have hNext := nativePreAge_succ_eq_postAge s0 hEmpty k
    (fun i => P.indices ((F.delete j).rep i)) (FrontAt.rep_live P (k+1) _ hG)
  let p := encodeAge (d+1) (nativePreAge s0 k (fun i => P.indices (F.rep i)))
  change encodeAge d (nativePostAge s0 k (fun i => P.indices ((F.delete j).rep i))) =
    codeProfile (d+1) p j.val at hAge
  have hRem : (F.delete j).active.card - d = F.active.card - (d+1) := by
    rw [hDel,Finset.card_erase_of_mem haActive]
    omega
  refine ⟨j,ha,hDel,hG,?_⟩
  change (⟨.code j.val,⟨d,(F.delete j).active.card-d,encodeAge d
    (nativePreAge s0 (k+1) (fun i => P.indices ((F.delete j).rep i)))⟩⟩ : Step) ∈
      outgoing ⟨d+1,F.active.card-(d+1),p⟩
  rw [hRem,hNext,hAge]
  exact outgoing_code_intro _ _ p j hReady

/-- Every event on a native triple preserves the occupied-front state or gives
one legal machine step. Both endpoints are fronts of that same triple. -/
theorem frontAt_step (P : NativeIndependentTuple s0 3) (hEmpty : s0.old = ∅)
    (k : Nat) (F : NativeBranchFront 3 d) (hF : P.FrontAt k F) :
    ∃ (d' : Nat) (G : NativeBranchFront 3 d'), P.FrontAt (k+1) G ∧
      ((FrontEvent P k F G none ∧ P.frontState (k+1) G = P.frontState k F) ∨
        ∃ kind, FrontEvent P k F G (some kind) ∧
          (⟨kind,P.frontState (k+1) G⟩ : Step) ∈ outgoing (P.frontState k F)) := by
  classical
  by_cases hSelected : ∃ a : Fin 3, k = resolvedFairCodingEvent s0 (P.indices a)
  · obtain ⟨a,ha⟩ := hSelected
    cases d with
    | zero =>
      obtain ⟨i,_⟩ := (F.mem_active a).mp ((hF.1 a).mpr ha.le)
      exact Fin.elim0 i
    | succ d =>
      obtain ⟨j,hj,_,hG,hs⟩ := P.frontAt_selected_code hEmpty k F hF a ha
      exact ⟨d,F.delete j,hG,Or.inr ⟨_,.code a j ha hj,hs⟩⟩
  let e := resolvedFairEvent s0 k
  let target := fun a : Fin 3 => 2 * P.indices a
  have hLater (a : Fin 3) (ha : a ∈ F.active) : k < resolvedFairCodingEvent s0 (P.indices a) :=
    lt_of_le_of_ne ((hF.1 a).mp ha) (fun he => hSelected ⟨a,he⟩)
  by_cases hNo : ∀ a b i, F.label a = some i → F.label b = some i →
      ∀ p ∈ e.block, e.edge p (target a) = e.edge p (target b)
  · obtain ⟨hG,he | ⟨hs,hd⟩⟩ := P.frontAt_no_split_step hEmpty k F hF hLater hNo
    · exact ⟨d,F,hG,Or.inl ⟨.quiet F,he⟩⟩
    · exact ⟨d,F,hG,Or.inr ⟨_,.cover F hd,hs⟩⟩
  push Not at hNo
  obtain ⟨a,b,i,ha,hb,x,hx,hDiff⟩ := hNo
  have hk : e.kind = .marker := by
    by_contra hn
    have hh := (resolvedFairEvent_certificate s0 k).front_no_split hn F target hF.2
      (FrontAt.live P k F hF)
    exact hDiff ((hh a b i i ha hb).mp rfl x
      (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hx))))
  have emit (u v : Fin 3) (hu : F.label u = some i) (hv : F.label v = some i)
      (h0 : e.edge x (target u) = false) (h1 : e.edge x (target v) = true) :
      ∃ (d' : Nat) (G : NativeBranchFront 3 d'), P.FrontAt (k+1) G ∧
        ∃ kind, FrontEvent P k F G (some kind) ∧
          (⟨kind,P.frontState (k+1) G⟩ : Step) ∈ outgoing (P.frontState k F) := by
    obtain ⟨G,hG,hAct,hs,hLabels⟩ := P.frontAt_marker_split hEmpty k F hF hk x hx i u v hu hv h0 h1
    exact ⟨_,G,hG,_,.split i hk x hx hAct hLabels,hs⟩
  have hOrient : (e.edge x (target a) = false ∧ e.edge x (target b) = true) ∨
      (e.edge x (target b) = false ∧ e.edge x (target a) = true) := by
    cases h1 : e.edge x (target a) <;> cases h2 : e.edge x (target b) <;> simp_all
  obtain ⟨w,G,hG,hs⟩ := hOrient.elim (fun h => emit a b ha hb h.1 h.2)
    (fun h => emit b a hb ha h.1 h.2)
  exact ⟨w,G,hG,Or.inr hs⟩

end NativeIndependentTuple
end Kk
