import Kk.NonedgeHistoryCount
import Mathlib.Tactic

/-!
# Finite chronological assembly with invisible events

An invisible event preserves the entire abstract state; a visible
event follows one actual machine transition. The chronological
sequence of only the visible events is then accepted, provided the
end state is done. The result does not assume a bound on invisible
events or count them in the machine's termination measure.
-/

namespace Kk.NonedgeHistory

def visibleEvents (event : Nat → Option Event) (k : Nat) : Nat → List Event
  | 0 => []
  | n+1 =>
      match event k with
      | none => visibleEvents event (k+1) n
      | some e => e :: visibleEvents event (k+1) n

def StutteringStep (s t : State) (e : Option Event) : Prop :=
  match e with
  | none => s = t
  | some a => next s a = some t

theorem accepts_visibleEvents (state : Nat → State) (event : Nat → Option Event)
    (k n : Nat) (hDone : state (k+n) = .done)
    (hStep : ∀ j, k ≤ j → j < k+n → StutteringStep (state j) (state (j+1)) (event j)) :
    Accepts (state k) (visibleEvents event k n) := by
  induction n generalizing k with
  | zero => simpa [visibleEvents,Accepts] using hDone
  | succ n ih =>
      have hTail : Accepts (state (k+1)) (visibleEvents event (k+1) n) :=
        ih (k+1) (by simpa only [show k+1+n = k+(n+1) by omega] using hDone)
          (fun j hj hlt => hStep j (by omega) (by omega))
      have hNow := hStep k le_rfl (by omega)
      cases he : event k with
      | none =>
          have hEq : state k = state (k+1) := by simpa [StutteringStep,he] using hNow
          simpa [visibleEvents,he,hEq] using hTail
      | some e =>
          have hNext : next (state k) e = some (state (k+1)) := by
            simpa [StutteringStep,he] using hNow
          simpa [visibleEvents,he,Accepts,hNext] using hTail

/-- The counted type receives the projected history once each local
step is supplied. No arbitrary fuel is introduced. -/
def historyOfStutteringTrace (state : Nat → State) (event : Nat → Option Event)
    (n : Nat) (hStart : state 0 = initialState) (hDone : state n = .done)
    (hStep : ∀ j < n, StutteringStep (state j) (state (j+1)) (event j)) :
    History :=
  ⟨visibleEvents event 0 n, by
    rw [← hStart]
    apply accepts_visibleEvents state event 0 n
    · simpa using hDone
    · intro j _ hj
      exact hStep j (by simpa using hj)⟩

theorem visibleEvents_length_le_measure
    (state : Nat → State) (event : Nat → Option Event)
    (k n : Nat) (hDone : state (k+n) = .done)
    (hStep : ∀ j, k ≤ j → j < k+n → StutteringStep (state j) (state (j+1)) (event j)) :
    (visibleEvents event k n).length ≤ measure (state k) :=
  accepts_length_le (accepts_visibleEvents state event k n hDone hStep)

end Kk.NonedgeHistory
