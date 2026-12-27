import IntegerLimits

/-! An order is constrained if there is a successful order at least as
large. Outside this initial interval one may fill the whole row with ℤ.
-/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections
variable {T : Gen} {X : Nat → Prop} {i j h : Nat} {x : Int}

def Under (X : Nat → Prop) (h : Nat) := ∃ k, h ≤ k ∧ X k

theorem Under.lower (r : Under X j) (l : i ≤ j) : Under X i := by
  obtain ⟨k,e,t⟩ := r
  exact ⟨k,Nat.le_trans l e,t⟩

def finish (T : Gen) (X : Nat → Prop) (h : Nat) (x : Int) :=
  Under X h → T h x

theorem finish_rule (one : X 1) (p : Compatible T) (sub : ∀ h x, T h x → Mix core marks h x) :
    LocalRule (finish T X) := by
  have add : Compatible (finish T X) := by
    constructor
    · intro x
      exact ⟨fun f => (p.base _).mp (f ⟨1,by omega,one⟩),fun e _ => (p.base _).mpr e⟩
    · exact fun i j x y a b k => p.plus _ _ _ _ (a (k.lower (by omega))) (b (k.lower (by omega)))
  apply rule_of_openings add
  intro N d y goal
  obtain ⟨n,_,g⟩ := serves (.reserve N d y) 0
  obtain ⟨M,b⟩ := g
  obtain ⟨no,safe⟩ := b T (fun h x i j t => global_protection (n+1) h x i j (sub h x t)) p
  refine ⟨M,fun r => no (r ⟨1,Nat.le_refl _,one⟩),?_⟩
  intro i j x w bh bx f r k
  have a : Fold (fun z => T 1 z ∨ Block d y M z) i x :=
    f.mono fun _ u => u.imp_left fun v => v ⟨1,Nat.le_refl _,one⟩
  exact safe i j x w bh bx a (r (k.lower (by omega)))
    fun e => goal (Nat.le_trans e bh) (k.lower e)

#print axioms finish_rule
end IntegerEncoding
