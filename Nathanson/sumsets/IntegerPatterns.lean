import IntegerCutoff

/-! An exact test, in terms of tags only, for the integer core. -/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections
open ProductIntersections.Encoding (Tag)

abbrev MatchTag := ProductIntersections.Encoding.Compatible

structure Pattern (X : Nat → Prop) (M : Tag → Prop) : Prop where
  single : ∀ t, M t → ¬ X (weight t)
  double : ∀ t u, M t → M u → ¬ MatchTag t u → ¬ X (weight t + weight u)
  cover : ∀ h, 0 < h → ¬ X h → Under X h →
    (∃ t, M t ∧ h=weight t) ∨
    ∃ t u, ¬ MatchTag t u ∧ h=weight t+weight u

def Good (X : Nat → Prop) := ¬ X 0 ∧ X 1 ∧ ∃ M, Pattern X M

inductive Chosen (X : Nat → Prop) (M : Tag → Prop) : List Marker → Prop
| nil : Chosen X M []
| one {a : Marker} (p : M a.tag) : Chosen X M [a]
| two {a b : Marker} (p : ¬ X (cost a+cost b)) : Chosen X M [a,b]

def rows (X : Nat → Prop) (M : Tag → Prop) (h : Nat) (x : Int) :=
  ∃ L, Expr core marks L h x ∧ Chosen X M L

variable {X : Nat → Prop} {M : Tag → Prop} {h : Nat} {x : Int} {L R : List Marker}

theorem ordinary_rows (p : Fold core h x) : rows X M h x :=
  ⟨[],Expr.nil marks p,.nil⟩

theorem sub_rows (_h : Nat) (_x : Int) (p : rows X M _h _x) : Mix core marks _h _x :=
  ⟨_,p.choose_spec.1⟩

theorem append_chosen (p : Pattern X M) (u : Chosen X M L) (v : Chosen X M R) :
    Chosen X M (L++R) ∨ 3 ≤ (L++R).length ∨ ∃ a b, L++R = [a,b] ∧ Joint a b := by
  cases u with
  | nil => exact .inl v
  | @one a s =>
    cases v with
    | nil => exact .inl (.one s)
    | @one b t =>
      by_cases c : Joint a b
      · exact .inr (.inr ⟨a,b,rfl,c⟩)
      · exact .inl (.two (p.double _ _ s t c))
    | two _ => exact .inr (.inl (by simp))
  | two r =>
    cases v with
    | nil => exact .inl (.two r)
    | one _ | two _ => exact .inr (.inl (by simp))

theorem add_rows (p : Pattern X M) : Compatible (rows X M) := by
  constructor
  · exact fun z => ⟨fun t => ((Mix.closed core marks).base _).mp (sub_rows _ _ t),
      fun e => ordinary_rows (Fold.zero_iff.mpr e)⟩
  · rintro i j x y ⟨L,f,u⟩ ⟨R,g,v⟩
    rcases append_chosen p u v with c|b
    · exact ⟨_,f.add g,c⟩
    · exact ordinary_rows (absorb (f.add g) (.inr b))

theorem rows_ok (p : Pattern X M) (ok : X h) (r : rows X M h x) : Fold core h x := by
  obtain ⟨L,e,c⟩ := r
  by_cases k : mass L < h
  · exact absorb e (.inl k)
  have l := e.budget
  have t : h=mass L := by omega
  subst h
  cases c with
  | nil => exact Fold.zero_iff.mpr e.cost_zero.2
  | @one a u => exact False.elim (p.single _ u (by simpa using ok))
  | @two a b u => exact False.elim (u (by simpa using ok))

theorem rows_bad (p : Pattern X M) (pos : 0<h) (bad : ¬ X h) (u : Under X h) :
    ∃ x, rows X M h x ∧ ¬ Fold core h x := by
  rcases p.cover h pos bad u with ⟨t,v,rfl⟩|⟨t,w,k,rfl⟩
  · obtain ⟨a,d,rfl⟩ := marked t
    exact ⟨a.val,⟨_,Expr.one _ d,.one v⟩,global_rigidity.hole d⟩
  · obtain ⟨a,d,rfl⟩ := marked t
    obtain ⟨b,e,rfl⟩ := marked w
    exact ⟨a.val+b.val,⟨_,(Expr.one core d).add (Expr.one core e),.two bad⟩,
      global_rigidity.pair_hole d e k⟩

theorem Good.build (g : Good X) :
    ∃ A, Strict A ∧ HasCore A core ∧ ∀ h, X h ↔ 0<h ∧ EqualAt core A h := by
  obtain ⟨z,o,M,p⟩ := g
  have rule := finish_rule o (add_rows p) sub_rows
  let A := tailSet rule
  have spec : ∀ h x, Persist A h x ↔ finish (rows X M) X h x := tail_exact rule
  have ok (h : Nat) (s : X h) : EqualAt core A h := by
    intro x
    rw [spec]
    exact ⟨fun t => rows_ok p s (t ⟨h,Nat.le_refl _,s⟩),fun f _ => ordinary_rows f⟩
  have c : HasCore A core :=
    fun x => Persist.one.symm.trans ((ok 1 o x).trans Fold.one)
  refine ⟨A,strict_tailSet rule,c,fun h => ⟨fun s => ⟨?_,ok h s⟩,?_⟩⟩
  · by_cases b : h=0
    · exact False.elim (z (b ▸ s))
    omega
  · rintro ⟨pos,e⟩
    apply Classical.byContradiction
    intro bad
    by_cases u : Under X h
    · obtain ⟨x,v,no⟩ := rows_bad p pos bad u
      exact no ((e x).mp ((spec h x).mpr fun _ => v))
    · obtain ⟨x,no⟩ := missing h
      have f := (e x).mp ((spec h x).mpr fun k => False.elim (u k))
      exact no ⟨_,Expr.nil _ f⟩

#print axioms Good.build
end IntegerEncoding
