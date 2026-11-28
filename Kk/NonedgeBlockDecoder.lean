import Kk.NonedgeDiaryBlock
import Kk.NonedgeProfileBridge
import Kk.NonedgeTraceAssembly
import Mathlib.Tactic

/-!
# Decode normalized retained blocks from the finite history

Bits refer to the negative/positive split labels, not coding order.
The survivor label is recorded by the decoder's recursion, not added
to the history type. After the first code a block has zero column to
the already coded vertex; this is the actual auxiliary birth rule.
-/

namespace Kk.NonedgeHistory
open NonedgeProfileBridge

structure DiaryBlock where
  size : Nat
  code : Option Bool
  bits : Bool × Bool
  deriving DecidableEq

def nextSurvivor (right : Bool) (e : Event) : Bool :=
  match e with
  | .codeLeft => true
  | .codeRight => false
  | _ => right

def decodeBlock (right : Bool) (s : State) (e : Event) : DiaryBlock :=
  match s,e with
  | .beforeSplit _,.lowerOne r => ⟨3-capacity r,none,(true,true)⟩
  | .beforeSplit _,.split => ⟨1,none,(false,true)⟩
  | .pair p,.lowerPair q =>
      ⟨pairCoverBlockSize q p,none,(essentialPairSupport q p).positive⟩
  | .pair _,.codeLeft => ⟨1,some false,(false,false)⟩
  | .pair _,.codeRight => ⟨1,some true,(false,false)⟩
  | .afterCode _,.lowerOne r =>
      ⟨3-capacity r,none,(!right,right)⟩
  | .afterCode _,.codeLast => ⟨1,some right,(false,false)⟩
  | _,_ => ⟨0,none,(false,false)⟩

def decodeBlocks (right : Bool) (s : State) : List Event → List DiaryBlock
  | [] => []
  | e::es =>
      match next s e with
      | none => []
      | some t => decodeBlock right s e :: decodeBlocks (nextSurvivor right e) t es

def historyBlocks (h : History) : List DiaryBlock :=
  decodeBlocks false initialState h.val

theorem decodeBlocks_length (right : Bool) (s : State) (es : List Event)
    (h : Accepts s es) :
    (decodeBlocks right s es).length = es.length := by
  induction es generalizing right s with
  | nil => rfl
  | cons e es ih =>
      cases he : next s e with
      | none => simp [Accepts,he] at h
      | some t =>
          have ht : Accepts t es := by simpa [Accepts,he] using h
          simp only [decodeBlocks,he,List.length_cons]
          exact congrArg Nat.succ (ih (nextSurvivor right e) t ht)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem decodeBlock_size_of_step :
    ∀ right s e, match next s e with
      | none => True
      | some _ => 1 ≤ (decodeBlock right s e).size ∧ (decodeBlock right s e).size ≤ 2 := by
  let (right : Bool) (s : State) (e : Event) : Decidable
      (match next s e with
       | none => True
       | some _ => 1 ≤ (decodeBlock right s e).size ∧ (decodeBlock right s e).size ≤ 2) := by
    split <;> infer_instance
  decide

theorem decodeBlocks_size (right : Bool) (s : State) (es : List Event)
    (h : Accepts s es) :
    ∀ b ∈ decodeBlocks right s es, 1 ≤ b.size ∧ b.size ≤ 2 := by
  induction es generalizing right s with
  | nil => simp [decodeBlocks]
  | cons e es ih =>
      cases he : next s e with
      | none => simp [Accepts,he] at h
      | some t =>
          have ht : Accepts t es := by simpa [Accepts,he] using h
          intro b hb
          simp only [decodeBlocks,he,List.mem_cons] at hb
          rcases hb with rfl | hb
          · have hs := decodeBlock_size_of_step right s e
            simpa only [he] using hs
          · exact ih (nextSurvivor right e) t ht b hb

/-- A complete accepted trace determines the exact block record,
even when the chronology contains arbitrarily many stuttering
events. State changes at omitted events cannot affect decoding. -/
def decodeChronological (right : Bool) (state : Nat → State)
    (event : Nat → Option Event) (k : Nat) : Nat → List DiaryBlock
  | 0 => []
  | n+1 =>
      match event k with
      | none => decodeChronological right state event (k+1) n
      | some e => decodeBlock right (state k) e ::
          decodeChronological (nextSurvivor right e) state event (k+1) n

theorem decodeChronological_eq (right : Bool) (state : Nat → State)
    (event : Nat → Option Event) (k n : Nat)
    (hStep : ∀ j, k ≤ j → j < k+n →
      StutteringStep (state j) (state (j+1)) (event j)) :
    decodeChronological right state event k n =
      decodeBlocks right (state k) (visibleEvents event k n) := by
  induction n generalizing right k with
  | zero => rfl
  | succ n ih =>
      have ht (j : Nat) (hj : k+1 ≤ j) (hl : j < k+1+n) :
          StutteringStep (state j) (state (j+1)) (event j) :=
        hStep j (by omega) (by omega)
      have hs := hStep k le_rfl (by omega)
      cases he : event k with
      | none =>
          have hEq : state k = state (k+1) := by
            simpa [StutteringStep,he] using hs
          simp only [decodeChronological,visibleEvents,he]
          rw [hEq]
          exact ih right (k+1) ht
      | some e =>
          have hNext : next (state k) e = some (state (k+1)) := by
            simpa [StutteringStep,he] using hs
          simp only [decodeChronological,visibleEvents,he,decodeBlocks,hNext]
          rw [ih (nextSurvivor right e) (k+1) ht]

/-- Associate a support kind with the literal nonempty two-sort support. -/
def supportOfKind (t : PairSupportKind) : Support :=
  match t with
  | .left => leftSupport
  | .right => rightSupport
  | .joint => jointSupport

theorem supportOfKind_surjective : Function.Surjective supportOfKind := by
  intro T
  rcases support_cases T with h | h | h
  · exact ⟨.left,h.symm⟩
  · exact ⟨.right,h.symm⟩
  · exact ⟨.joint,h.symm⟩

theorem supportOfKind_value (t : PairSupportKind) (p : Bounds) :
    toAge p (supportOfKind t) = t.valAt p := by
  cases t <;> simp [supportOfKind,PairSupportKind.valAt]

theorem supportOfKind_bits (t : PairSupportKind) :
    (decide ((0 : Fin 2) ∈ (supportOfKind t).1),
      decide ((1 : Fin 2) ∈ (supportOfKind t).1)) = t.positive := by
  cases t <;> decide

/-- The actual essential support, as defined by a strict change and
equality on every proper subset, is the decoder's support kind. -/
theorem minimalDrop_of_actual_support (q p : Bounds) (t : PairSupportKind)
    (hDrop : toAge q (supportOfKind t) < toAge p (supportOfKind t))
    (hMin : ∀ U : Support, U.1 ⊆ (supportOfKind t).1 →
      U.1 ≠ (supportOfKind t).1 → toAge q U = toAge p U) :
    t.MinimalDrop q p := by
  refine ⟨by simpa only [supportOfKind_value] using hDrop,?_⟩
  intro ht
  subst t
  have hL := hMin leftSupport (by decide) (by decide)
  have hR := hMin rightSupport (by decide) (by decide)
  exact ⟨by simpa using hL,by simpa using hR⟩

theorem markerPairClip_strict_descriptor :
    ∀ p : Bounds, ∀ right : Bool,
      IsProfile p → markerPairClip p right ≠ p →
      essentialPairSupport (markerPairClip p right) p =
        (if right then .right else .left) ∧
      pairCoverBlockSize (markerPairClip p right) p = 1 := by
  decide

end Kk.NonedgeHistory
