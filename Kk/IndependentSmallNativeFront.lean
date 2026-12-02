import Kk.IndependentSmallTransitionDictionary
import Kk.ResolvedEventBirthGeometry
import Kk.ResolvedEventProjection
import Kk.ResolvedFairCodingNeutrality

/-!
# Ordered occupied selected fronts

Keep chronological terminal labels separate from the current ordered
branches. Each live selected terminal has one label and every branch
has an actual representative. The old-column equivalence is exact.
The representative is retained at a nonsplitting event and at a
survivor, and may be chosen anew at a split. The new age never depends
on that choice because it is a pullback along the same parent map.
-/

namespace Kk
open IndependentSmall

structure NativeBranchFront (q d : Nat) where
  label : Fin q → Option (Fin d)
  rep : Fin d → Fin q
  rep_label : ∀ i, label (rep i) = some i

namespace NativeBranchFront

variable {q d : Nat}

def active (F : NativeBranchFront q d) : Finset (Fin q) :=
  Finset.univ.filter (fun a => (F.label a).isSome)

theorem mem_active (F : NativeBranchFront q d) (a : Fin q) :
    a ∈ F.active ↔ ∃ i, F.label a = some i := by
  cases h : F.label a <;> simp [active,h]

theorem rep_injective (F : NativeBranchFront q d) : Function.Injective F.rep := by
  intro i j h
  have he := congrArg F.label h
  rw [F.rep_label i,F.rep_label j] at he
  exact Option.some.inj he

theorem rep_active (F : NativeBranchFront q d) (i : Fin d) :
    F.rep i ∈ F.active :=
  (F.mem_active _).mpr ⟨i,F.rep_label i⟩

theorem width_le_active (F : NativeBranchFront q d) : d ≤ F.active.card := by
  classical
  have hSub : Finset.univ.image F.rep ⊆ F.active := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact F.rep_active i
  have hCard := Finset.card_le_card hSub
  rwa [Finset.card_image_of_injective _ F.rep_injective,Finset.card_univ,Fintype.card_fin] at hCard

theorem width_le_q (F : NativeBranchFront q d) : d ≤ q := by
  have h := Finset.card_le_card (Finset.subset_univ F.active)
  exact F.width_le_active.trans (by simpa using h)

/-- A mixed occupied branch contains one extra terminal beyond the
chosen representatives. Thus a real split consumes a remaining split. -/
theorem width_lt_active_of_mixed (F : NativeBranchFront q d) (j : Fin d)
    (a b : Fin q) (ha : F.label a = some j) (hb : F.label b = some j)
    (hab : a ≠ b) : d < F.active.card := by
  classical
  have hExtra : ∃ c : Fin q, F.label c = some j ∧ c ≠ F.rep j := by
    by_cases h : a = F.rep j
    · exact ⟨b,hb,fun he => hab (h.trans he.symm)⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨c,hc,hne⟩ := hExtra
  let R := Finset.univ.image F.rep
  have hNot : c ∉ R := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have hj : i = j := by
      have hh := F.rep_label i
      rw [hi,hc] at hh
      exact (Option.some.inj hh).symm
    subst i
    exact hne hi.symm
  have hSub : insert c R ⊆ F.active := by
    intro x hx
    rcases Finset.mem_insert.mp hx with he | hm
    · subst x
      exact (F.mem_active _).mpr ⟨j,hc⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
      exact F.rep_active i
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem hNot] at hCard
  have hR : R.card = d := by
    unfold R
    rw [Finset.card_image_of_injective _ F.rep_injective,Finset.card_univ,Fintype.card_fin]
  rw [hR] at hCard
  omega

/-- Only the actual live vertices are compared. Distinct representatives
are separated by some old column, not merely by their names. -/
def Matches (F : NativeBranchFront q d) (E : Nat → Nat → Bool)
    (P : Finset Nat) (target : Fin q → Nat) : Prop :=
  ∀ a b i j, F.label a = some i → F.label b = some j →
    (i = j ↔ ∀ p ∈ P, E p (target a) = E p (target b))

theorem representative_columns (F : NativeBranchFront q d)
    {E : Nat → Nat → Bool} {P : Finset Nat} {target : Fin q → Nat}
    (hF : F.Matches E P target) {a : Fin q} {i : Fin d}
    (ha : F.label a = some i) :
    ∀ p ∈ P, E p (target a) = E p (target (F.rep i)) :=
  (hF a (F.rep i) i i ha (F.rep_label i)).mp rfl

theorem representatives_distinct (F : NativeBranchFront q d)
    {E : Nat → Nat → Bool} {P : Finset Nat} {target : Fin q → Nat}
    (hF : F.Matches E P target) (i j : Fin d) (hne : i ≠ j) :
    ∃ p ∈ P, E p (target (F.rep i)) ≠ E p (target (F.rep j)) := by
  classical
  by_contra hn
  apply hne
  apply (hF (F.rep i) (F.rep j) i j (F.rep_label i) (F.rep_label j)).mpr
  intro p hp
  by_contra he
  exact hn ⟨p,hp,he⟩

/-- The initial occupied class contains all chronological labels. -/
def initial (q : Nat) : NativeBranchFront (q+1) 1 :=
  ⟨fun _ => some 0,fun _ => 0,fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl⟩

theorem initial_matches (q : Nat) (E : Nat → Nat → Bool)
    (target : Fin (q+1) → Nat) :
    (initial q).Matches E ∅ target := by
  intro a b i j _ _
  exact ⟨fun _ p hp => False.elim (Finset.notMem_empty p hp),
    fun _ => Subsingleton.elim _ _⟩

theorem initial_active (q : Nat) : (initial q).active = Finset.univ := by
  ext a
  simp [active,initial]

/-- Equality of old columns is enough to transport the same front
to a different literal presentation of the chronological cut. -/
theorem matches_transport (F : NativeBranchFront q d)
    {E E' : Nat → Nat → Bool} {P P' : Finset Nat} {target : Fin q → Nat}
    (hF : F.Matches E P target)
    (hCols : ∀ a b i j, F.label a = some i → F.label b = some j →
      ((∀ p ∈ P, E p (target a) = E p (target b)) ↔
       (∀ p ∈ P', E' p (target a) = E' p (target b)))) :
    F.Matches E' P' target := by
  intro a b i j ha hb
  exact (hF a b i j ha hb).trans (hCols a b i j ha hb)

/-- Keep precisely the same representatives if no old class is split. -/
theorem matches_post_no_split (F : NativeBranchFront q d)
    {e : ResolvedEvent} {target : Fin q → Nat}
    (hF : F.Matches e.edge e.preOld target)
    (hNo : ∀ a b i, F.label a = some i → F.label b = some i →
      ∀ p ∈ e.block, e.edge p (target a) = e.edge p (target b)) :
    F.Matches e.edge e.postOld target := by
  intro a b i j ha hb
  constructor
  · intro he p hp
    subst j
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hF a b i i ha hb).mp rfl p hp
    · exact hNo a b i ha hb p (List.mem_toFinset.mp hp)
  · intro hPost
    apply (hF a b i j ha hb).mpr
    intro p hp
    exact hPost p (Finset.mem_union.mpr (Or.inl hp))

end NativeBranchFront

/-- The unique new branch index obtained by inserting the positive
daughter immediately after its negative sibling. -/
def orderedSplitLift (d : Nat) (j i : Fin d) (b : Bool) : Fin (d+1) :=
  ⟨if i.val < j.val then i.val
    else if i.val = j.val then i.val + (if b then 1 else 0)
    else i.val+1,by
    have hi := i.isLt
    split_ifs <;> omega⟩

/-- These are purely finite index identities, checked exhaustively in
the only widths needed for the independent triple. No graph table or
history enumeration enters the decision procedure. -/
theorem orderedSplitLift_data (d : Nat) (hd : d+1 ≤ 3) :
    ∀ j : Fin d,
      orderedSplitLift d j j false = j.castSucc ∧
      orderedSplitLift d j j true = positiveDaughter d j ∧
      (∀ i b, collapseSort d j (orderedSplitLift d j i b) = i) ∧
      (∀ i b, (b = true → i = j) →
        (orderedSplitLift d j i b = positiveDaughter d j ↔ b = true)) ∧
      (∀ i k b c, (b = true → i = j) → (c = true → k = j) →
        (orderedSplitLift d j i b = orderedSplitLift d j k c ↔ i = k ∧ b = c)) ∧
      (∀ t : Fin (d+1), t ≠ j.castSucc →
        t ≠ positiveDaughter d j →
        collapseSort d j t ≠ j ∧
          orderedSplitLift d j (collapseSort d j t) false = t) := by
  have hh : d ≤ 2 := by omega
  interval_cases d <;> decide

namespace NativeBranchFront
variable {q d : Nat}

def splitLabels (F : NativeBranchFront q d) (j : Fin d)
    (bits : Fin q → Bool) (a : Fin q) : Option (Fin (d+1)) :=
  (F.label a).map (fun i => orderedSplitLift d j i (bits a))

theorem splitLabels_some (F : NativeBranchFront q d) (j : Fin d)
    (bits : Fin q → Bool) (a : Fin q) (t : Fin (d+1)) :
    F.splitLabels j bits a = some t ↔
      ∃ i, F.label a = some i ∧ orderedSplitLift d j i (bits a) = t := by
  cases h : F.label a <;> simp [splitLabels,h]

theorem splitLabels_occupied (F : NativeBranchFront q d) (hd : d+1 ≤ 3)
    (j : Fin d) (bits : Fin q → Bool)
    (hOnly : ∀ a i, F.label a = some i → bits a = true → i = j)
    (hNeg : ∃ a, F.label a = some j ∧ bits a = false)
    (hPos : ∃ a, F.label a = some j ∧ bits a = true) :
    ∀ t, ∃ a, F.splitLabels j bits a = some t := by
  obtain ⟨hN,hP,_hParent,_hBit,_hEq,hOther⟩ := orderedSplitLift_data d hd j
  intro t
  by_cases hn : t = j.castSucc
  · subst t
    obtain ⟨a,ha,hb⟩ := hNeg
    exact ⟨a,(F.splitLabels_some j bits a _).mpr ⟨j,ha,by rw [hb,hN]⟩⟩
  · by_cases hp : t = positiveDaughter d j
    · subst t
      obtain ⟨a,ha,hb⟩ := hPos
      exact ⟨a,(F.splitLabels_some j bits a _).mpr ⟨j,ha,by rw [hb,hP]⟩⟩
    · obtain ⟨hNe,hLift⟩ := hOther t hn hp
      let i := collapseSort d j t
      let a := F.rep i
      have ha : F.label a = some i := F.rep_label i
      have hb : bits a = false := by
        cases hh : bits a
        · rfl
        · exact False.elim (hNe (hOnly a i ha hh))
      exact ⟨a,(F.splitLabels_some j bits a t).mpr ⟨i,ha,by rw [hb]; exact hLift⟩⟩

noncomputable def split (F : NativeBranchFront q d) (hd : d+1 ≤ 3)
    (j : Fin d) (bits : Fin q → Bool)
    (hOnly : ∀ a i, F.label a = some i → bits a = true → i = j)
    (hNeg : ∃ a, F.label a = some j ∧ bits a = false)
    (hPos : ∃ a, F.label a = some j ∧ bits a = true) :
    NativeBranchFront q (d+1) :=
  let h := F.splitLabels_occupied hd j bits hOnly hNeg hPos
  ⟨F.splitLabels j bits,fun t => Classical.choose (h t),
    fun t => Classical.choose_spec (h t)⟩

theorem split_active (F : NativeBranchFront q d) (hd : d+1 ≤ 3)
    (j : Fin d) (bits : Fin q → Bool)
    (hOnly : ∀ a i, F.label a = some i → bits a = true → i = j)
    (hNeg : ∃ a, F.label a = some j ∧ bits a = false)
    (hPos : ∃ a, F.label a = some j ∧ bits a = true) :
    (F.split hd j bits hOnly hNeg hPos).active = F.active := by
  ext a
  rw [mem_active,mem_active]
  change (∃ t, F.splitLabels j bits a = some t) ↔ _
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨i,hi,_⟩ := (F.splitLabels_some j bits a t).mp ht
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,(F.splitLabels_some j bits a _).mpr ⟨i,hi,rfl⟩⟩

theorem split_parent_label (F : NativeBranchFront q d) (hd : d+1 ≤ 3)
    (j : Fin d) (bits : Fin q → Bool)
    (hOnly : ∀ a i, F.label a = some i → bits a = true → i = j)
    (hNeg : ∃ a, F.label a = some j ∧ bits a = false)
    (hPos : ∃ a, F.label a = some j ∧ bits a = true)
    (a : Fin q) (t : Fin (d+1))
    (ht : (F.split hd j bits hOnly hNeg hPos).label a = some t) :
    F.label a = some (collapseSort d j t) ∧
      (bits a = true ↔ t = positiveDaughter d j) := by
  obtain ⟨_,_,hParent,hBit,_,_⟩ := orderedSplitLift_data d hd j
  obtain ⟨i,hi,he⟩ := (F.splitLabels_some j bits a t).mp ht
  have heP : collapseSort d j t = i := by rw [← he,hParent]
  exact ⟨by rw [heP]; exact hi,by rw [← he]; exact (hBit i (bits a) (hOnly a i hi)).symm⟩

/-- A literal survivor label is determined by the unique increasing
section which omits the coded branch. -/
def deleteBranchLabel (j : Fin (d+1)) (o : Option (Fin (d+1))) : Option (Fin d) :=
  o.bind (j.insertNth (α := fun _ => Option (Fin d)) none some)

theorem deleteBranchLabel_some (j : Fin (d+1)) (o : Option (Fin (d+1))) (i : Fin d) :
    deleteBranchLabel j o = some i ↔ o = some (Fin.succAboveEmb j i) := by
  cases o with
  | none => simp [deleteBranchLabel]
  | some k =>
    rcases j.eq_self_or_eq_succAbove k with rfl | ⟨l,rfl⟩
    · simp [deleteBranchLabel, Fin.succAboveEmb_apply]
    · simp [deleteBranchLabel, Fin.succAboveEmb_apply]

def delete (F : NativeBranchFront q (d+1))
    (j : Fin (d+1)) : NativeBranchFront q d :=
  ⟨fun a => deleteBranchLabel j (F.label a),
    fun i => F.rep (Fin.succAboveEmb j i),
    fun i => (deleteBranchLabel_some j _ i).mpr (F.rep_label _)⟩

theorem delete_label (F : NativeBranchFront q (d+1))
    (j : Fin (d+1)) (a : Fin q) (i : Fin d) :
    (F.delete j).label a = some i ↔ F.label a = some (Fin.succAboveEmb j i) :=
  deleteBranchLabel_some j _ i

theorem delete_active (F : NativeBranchFront q (d+1))
    (j : Fin (d+1)) (a : Fin q) (ha : F.label a = some j)
    (hOnly : ∀ b, F.label b = some j → b = a) :
    (F.delete j).active = F.active.erase a := by
  classical
  ext b
  rw [mem_active,Finset.mem_erase,mem_active]
  constructor
  · rintro ⟨i,hi⟩
    have hh := (F.delete_label j b i).mp hi
    refine ⟨?_,⟨_,hh⟩⟩
    intro he
    subst b
    rw [ha] at hh
    exact Fin.succAbove_ne j i (Option.some.inj hh).symm
  · rintro ⟨hne,i,hi⟩
    have hij : i ≠ j := by
      intro he
      subst i
      exact hne (hOnly b hi)
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (x := i) (y := j) hij
    have hk' : Fin.succAboveEmb j k = i := by
      simpa only [Fin.succAboveEmb_apply] using hk
    exact ⟨k,(F.delete_label j b k).mpr (by rw [hk']; exact hi)⟩

theorem delete_matches (F : NativeBranchFront q (d+1))
    (j : Fin (d+1)) {E : Nat → Nat → Bool} {P : Finset Nat}
    {target : Fin q → Nat} (hF : F.Matches E P target) :
    (F.delete j).Matches E P target := by
  intro a b i k ha hb
  have hOld := hF a b _ _ ((F.delete_label j a i).mp ha)
    ((F.delete_label j b k).mp hb)
  exact ((Fin.succAboveEmb j).injective.eq_iff).symm.trans hOld

end NativeBranchFront

/-- The new column at a block determines all its members' bits, and
old columns are never lost. This is the exact refinement relation. -/
theorem ResolvedEventCertificate.post_columns_iff
    {W : Set Nat} {r : Nat} {e : ResolvedEvent}
    (h : ResolvedEventCertificate W r e) (x : Nat) (hx : x ∈ e.block)
    (v w : Nat) (hv : v ∈ W) (hw : w ∈ W) :
    (∀ p ∈ e.postOld, e.edge p v = e.edge p w) ↔
      (∀ p ∈ e.preOld, e.edge p v = e.edge p w) ∧ e.edge x v = e.edge x w := by
  constructor
  · intro hp
    exact ⟨fun p hm => hp p (Finset.mem_union.mpr (Or.inl hm)),
      hp x (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hx)))⟩
  · rintro ⟨hOld,hBit⟩ p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hOld p hp
    · have hp' := List.mem_toFinset.mp hp
      exact (h.block_live_uniform p x v hp' hx hv).trans
        (hBit.trans (h.block_live_uniform p x w hp' hx hw).symm)

/-- A cover or code cannot split any occupied selected old class. -/
theorem ResolvedEventCertificate.front_no_split
    {W : Set Nat} {r q d : Nat} {e : ResolvedEvent}
    (h : ResolvedEventCertificate W r e) (hKind : e.kind ≠ .marker)
    (F : NativeBranchFront q d) (target : Fin q → Nat)
    (hF : F.Matches e.edge e.preOld target)
    (hLive : ∀ a i, F.label a = some i → target a ∈ W) :
    F.Matches e.edge e.postOld target := by
  apply F.matches_post_no_split hF
  intro a b i ha hb p hp
  have hOld := (hF a b i i ha hb).mp rfl
  by_cases hc : e.kind = .cover
  · exact h.cover_no_split hc p hp (target a) (target b)
      (hLive a i ha) (hLive b i hb) hOld
  · have hk : e.kind = .code := by cases he : e.kind <;> simp_all
    have hBlock := h.code_block hk
    have he : p = r := by simpa [hBlock] using hp
    subst p
    exact h.code_no_split hk (target a) (target b)
      (hLive a i ha) (hLive b i hb) hOld

/-- At a selected code the actual live class contains only that
selected terminal, as a consequence of the real code certificate. -/
theorem ResolvedEventCertificate.front_code_singleton
    {W : Set Nat} {r q d : Nat} {e : ResolvedEvent}
    (h : ResolvedEventCertificate W r e) (hKind : e.kind = .code)
    (F : NativeBranchFront q d) (target : Fin q → Nat)
    (hF : F.Matches e.edge e.preOld target)
    (hLive : ∀ a i, F.label a = some i → target a ∈ W)
    (hInj : Function.Injective target)
    (a : Fin q) (j : Fin d) (ha : F.label a = some j) (hr : target a = r) :
    ∀ b, F.label b = some j → b = a := by
  intro b hb
  have hCols := (hF b a j j hb ha).mp rfl
  cases h with
  | marker => simp at hKind
  | cover => simp at hKind
  | code s hR hSat hExact hSingleton hConst =>
      apply hInj
      rw [hr]
      apply hSingleton (target b) (hLive b j hb)
      apply (hExact (target b) (hLive b j hb) r hR).mpr
      intro p hp
      rw [← hr]
      exact hCols p hp

/-- A genuine selected marker split determines its sole old parent
and the positive and negative occupied daughters. The proof uses
the actual certificate, not an abstract restriction on the history. -/
theorem ResolvedEventCertificate.marker_front_split
    {W : Set Nat} {r q d : Nat} {e : ResolvedEvent}
    (h : ResolvedEventCertificate W r e) (hk : e.kind = .marker)
    (F : NativeBranchFront q d) (target : Fin q → Nat)
    (hF : F.Matches e.edge e.preOld target)
    (hLive : ∀ a i, F.label a = some i → target a ∈ W)
    (x : Nat) (hx : x ∈ e.block) (j : Fin d)
    (a b : Fin q) (ha : F.label a = some j) (hb : F.label b = some j)
    (hNeg : e.edge x (target a) = false) (hPos : e.edge x (target b) = true) :
    d < F.active.card ∧
      ∀ c i, F.label c = some i → e.edge x (target c) = true → i = j := by
  refine ⟨F.width_lt_active_of_mixed j a b ha hb ?_,?_⟩
  · intro he
    subst b
    rw [hNeg] at hPos
    cases hPos
  · intro c i hc hBit
    apply (hF c b i j hc hb).mpr
    exact h.marker_positive_same_old hk x hx (target c) (target b)
      (hLive c i hc) (hLive b j hb) hBit hPos

/-- The constructed ordered daughter front satisfies the exact
post-column equivalence and has precisely the required parent/bit
geometry for the native split age table. -/
theorem ResolvedEventCertificate.front_split_matches
    {W : Set Nat} {r q d : Nat} {e : ResolvedEvent}
    (h : ResolvedEventCertificate W r e) (F : NativeBranchFront q d)
    (target : Fin q → Nat) (hF : F.Matches e.edge e.preOld target)
    (hLive : ∀ a i, F.label a = some i → target a ∈ W)
    (hd : d+1 ≤ 3) (x : Nat) (hx : x ∈ e.block) (j : Fin d)
    (hOnly : ∀ a i, F.label a = some i → e.edge x (target a) = true → i = j)
    (hNeg : ∃ a, F.label a = some j ∧ e.edge x (target a) = false)
    (hPos : ∃ a, F.label a = some j ∧ e.edge x (target a) = true) :
    let G := F.split hd j (fun a => e.edge x (target a)) hOnly hNeg hPos
    G.Matches e.edge e.postOld target ∧
    (∀ p ∈ e.preOld, ∀ i,
      e.edge p (target (G.rep i)) = e.edge p (target (F.rep (collapseSort d j i)))) ∧
    ∀ p ∈ e.block, ∀ i, e.edge p (target (G.rep i)) =
      decide (i = positiveDaughter d j) := by
  classical
  dsimp only
  let bits := fun a => e.edge x (target a)
  let G := F.split hd j bits hOnly hNeg hPos
  obtain ⟨_,_,_,_,hEq,_⟩ := orderedSplitLift_data d hd j
  refine ⟨?_,?_,?_⟩
  · intro a b i k ha hb
    obtain ⟨u,hu,hUi⟩ := (F.splitLabels_some j bits a i).mp ha
    obtain ⟨v,hv,hVk⟩ := (F.splitLabels_some j bits b k).mp hb
    have hLabels : i = k ↔ u = v ∧ bits a = bits b := by
      rw [← hUi,← hVk]
      exact hEq u v (bits a) (bits b) (hOnly a u hu) (hOnly b v hv)
    rw [hLabels,h.post_columns_iff x hx _ _ (hLive a u hu) (hLive b v hv)]
    exact and_congr_left' (hF a b u v hu hv)
  · intro p hp i
    have hOld := (F.split_parent_label hd j bits hOnly hNeg hPos
      (G.rep i) i (G.rep_label i)).1
    exact F.representative_columns hF hOld p hp
  · intro p hp i
    obtain ⟨hOld,hBit⟩ := F.split_parent_label hd j bits hOnly hNeg hPos
      (G.rep i) i (G.rep_label i)
    rw [h.block_live_uniform p x (target (G.rep i)) hp hx (hLive _ _ hOld)]
    change bits (G.rep i) = decide (i = positiveDaughter d j)
    by_cases hi : i = positiveDaughter d j
    · rw [decide_eq_true hi]
      exact hBit.mpr hi
    · rw [decide_eq_false_iff_not.mpr hi]
      cases hb : bits (G.rep i)
      · rfl
      · exact False.elim (hi (hBit.mp hb))

end Kk
