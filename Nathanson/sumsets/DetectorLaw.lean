import DetectorWords

/-! The semigroup law, its countability, and the prescribed core. -/
set_option autoImplicit false
namespace Nathanson.Detector


inductive Item {V J : Type} (r : Rules V J)
| raw (a : Token V J) (W : List (Token V J))
| prize (k : (Nat × J))
| dead

open Item Token
variable {V J : Type} {r : Rules V J}

def wrap (r : Rules V J) : List (Token V J) → Item r
| [] => dead
| a::W => raw a W

noncomputable def norm (r : Rules V J) (W : List (Token V J)) : Item r := by
  classical
  exact if Valid r W then if e : Terminal r W then prize e.choose else wrap r W else dead

noncomputable def compose (r : Rules V J) : Item r → Item r → Item r
| .raw a U, .raw b V => norm r ((a::U)++(b::V))
| _,_ => dead

variable {L W : List (Token V J)} {k : (Nat × J)}

theorem norm_eq (p : Term r L k) : norm r L = prize k := by
  rw [norm,ite_eq_left p.valid,dite_eq_left (show Terminal r L from ⟨k,p⟩)]
  congr 1
  exact Term.unique (Exists.choose_spec (show Terminal r L from ⟨k,p⟩)) p

theorem norm_nil (p : ¬Valid r L) : norm r L = dead := by
  rw [norm,ite_eq_right p]

theorem norm_valid (p : norm r L ≠ dead) : Valid r L :=
  Classical.byContradiction fun n => p (norm_nil n)

theorem norm_prize (p : norm r L = prize k) : Term r L k := by
  unfold norm at p
  split at p
  · split at p
    next t =>
      rw [←Item.prize.inj p]
      exact t.choose_spec
    next => cases L <;> cases p
  next => cases p

theorem norm_raw {a : Token V J} (p : norm r L = raw a W) : L = a::W := by
  unfold norm at p
  split at p
  · split at p
    next => cases p
    next =>
      cases L with
      | nil => cases p
      | cons b B => cases p; rfl
  next => cases p

theorem compose_wrap (r : Rules V J) (p : L≠[]) (q : W≠[]) :
    compose r (wrap r L) (wrap r W) = norm r (L++W) := by
  cases L with
  | nil => exact False.elim (p rfl)
  | cons a U =>
    cases W with
    | nil => exact False.elim (q rfl)
    | cons => rfl

theorem compose_norm_left (r : Rules V J) (p : L≠[]) (q : W≠[]) :
    compose r (norm r L) (wrap r W) = norm r (L++W) := by
  by_cases u : Valid r L
  · by_cases e : Terminal r L
    · rw [norm_eq e.choose_spec,norm_nil (e.right q)]
      rfl
    have k : norm r L = wrap r L := by rw [norm,ite_eq_left u,dite_eq_right e]
    rw [k,compose_wrap r p q]
  rw [norm_nil u,norm_nil (fun s => u s.prefix)]
  rfl

theorem compose_norm_right (r : Rules V J) (p : L≠[]) (q : W≠[]) :
    compose r (wrap r L) (norm r W) = norm r (L++W) := by
  by_cases u : Valid r W
  · by_cases e : Terminal r W
    · rw [norm_eq e.choose_spec,norm_nil (e.left p)]
      cases L <;> rfl
    have k : norm r W = wrap r W := by rw [norm,ite_eq_left u,dite_eq_right e]
    rw [k,compose_wrap r p q]
  rw [norm_nil u,norm_nil (fun s => u s.suffix)]
  cases L <;> rfl

theorem right_dead (x : Item r) : compose r x dead = dead := by cases x <;> rfl
theorem right_prize (x : Item r) (k : (Nat × J)) : compose r x (prize k) = dead := by cases x <;> rfl

theorem associative (x y z : Item r) :
    compose r (compose r x y) z = compose r x (compose r y z) := by
  cases x with
  | dead | prize => rfl
  | raw a A =>
    cases y with
    | dead | prize => rfl
    | raw b B =>
      cases z with
      | dead => rw [right_dead]; rfl
      | prize => rw [right_prize]; rfl
      | raw c D =>
        have f := compose_norm_left r (L:=(a::A)++(b::B)) (W:=c::D) (by simp) (by simp)
        have g := compose_norm_right r (L:=a::A) (W:=(b::B)++(c::D)) (by simp) (by simp)
        rw [List.append_assoc] at f
        exact f.trans g.symm

noncomputable instance (r : Rules V J) : Semigroup (Item r) where
  mul := compose r
  mul_assoc := associative

def core (r : Rules V J) : Set (Item r) :=
  {x | ∀ v, x ≠ raw (.atom v) []}

def pool (A : Set (Item r)) : Set V := {v | raw (.atom v) [] ∈ A}

def enlarge (r : Rules V J) (B : Set V) : Set (Item r) :=
  core r ∪ {x | ∃ v ∈ B, x = raw (.atom v) []}

theorem no_atom (r : Rules V J) (v : V) : raw (.atom v) [] ∉ core r := fun t => t v rfl

theorem pool_enlarge (r : Rules V J) (B : Set V) : pool (enlarge r B)=B := by
  ext v
  constructor
  · rintro (u|⟨w,t,h⟩)
    · exact False.elim (no_atom _ _ u)
    cases h
    exact t
  exact fun p => .inr ⟨v,p,rfl⟩

def tokenCode : Token V J → V ⊕ ((Nat × J) × Nat) ⊕ Nat
| .atom v => .inl v
| .ask n j => .inr (.inl ((n,j),0))
| .gate n j => .inr (.inl ((n,j),1))
| .back n j => .inr (.inl ((n,j),2))
| .pad i => .inr (.inr i)

def itemCode : Item r → (Token V J × List (Token V J)) ⊕ (Nat × J) ⊕ Unit
| .raw a U => .inl (a,U)
| .prize j => .inr (.inl j)
| .dead => .inr (.inr ())

instance [Countable V] [Countable J] : Countable (Token V J) :=
  Function.Injective.countable (f:=tokenCode) (by
    intro a b
    cases a <;> cases b <;> simp [tokenCode])

instance [Countable V] [Countable J] : Countable (Item r) :=
  Function.Injective.countable (f:=itemCode) (by
    intro a b
    cases a <;> cases b <;> simp [itemCode])

#print axioms associative
end Nathanson.Detector
