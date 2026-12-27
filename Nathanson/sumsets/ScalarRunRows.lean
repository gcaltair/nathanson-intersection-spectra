import ScalarIntrinsic

/-!
# Executable finite sumsets and weighted rows

The function table stores rows in increasing order. Each positive degree
uses one seed and an already computed row. Thus we only convolve with a
seed set, even if a previous row has many elements. At degree zero the
only permitted value is zero.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar.Run
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G]
  {C D A B : Finset G} {U : Nat → Finset G} {e n h k : Nat} {x y : G}

/-- Pairwise sums of two finite sets. -/
def plus (A B : Finset G) : Finset G :=
  A.biUnion (fun x => B.image (fun y => x+y))

theorem mem_plus : x ∈ plus A B ↔ ∃ a∈A, ∃ b∈B, a+b=x := by
  simp only [plus, Finset.mem_biUnion, Finset.mem_image]

/-- All sums of exactly h letters from C. -/
def sums (C : Finset G) : Nat → Finset G
  | 0 => {0}
  | h+1 => plus C (sums C h)

theorem mem_sums : x ∈ sums C h ↔ x ∈ Sums (C:Set G) h := by
  induction h generalizing x with
  | zero => simp only [sums, Finset.mem_singleton, sum_zero]
  | succ h ih =>
    simp only [sums,mem_plus,ih,sum_succ,Finset.mem_coe]

/-- Convert a table of finite sets into a table of sets. -/
def view (T : Nat → Finset G) (i : Nat) : Set G := T i

theorem view_sums (C : Finset G) : view (sums C) = Sums (C:Set G) :=
  funext fun _ => Set.ext fun _ => mem_sums

/-- Weighted generators at degree i, including the scalar contribution. -/
def inputs (e : Nat) (U : Nat → Finset G) (D : Finset G) (i : Nat) : Finset G :=
  U i ∪ (if i=e then D else ∅)

omit [AddCommGroup G] in
theorem mem_inputs :
    x ∈ inputs e U D h ↔ x∈U h ∨ h=e ∧ x∈D := by
  unfold inputs
  by_cases a : h=e <;> simp [a]

/-- Combine one generator with an earlier row. -/
def advance (V R : Nat → Finset G) (h : Nat) : Finset G :=
  (Finset.range h).biUnion (fun i => plus (V (i+1)) (R (h-(i+1))))

theorem mem_advance {V R : Nat → Finset G} :
    x∈advance V R h ↔ ∃ i j, 0<i ∧ i+j=h ∧ ∃ a∈V i, ∃ b∈R j, a+b=x := by
  simp only [advance,Finset.mem_biUnion,Finset.mem_range,mem_plus]
  constructor
  · rintro ⟨i,t,a,p,b,q,r⟩
    exact ⟨i+1,h-(i+1),by omega,by omega,a,p,b,q,r⟩
  rintro ⟨i,j,t,g,a,p,b,q,r⟩
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨i,by omega,a,p,b,?_,r⟩
    rwa [show h-(i+1)=j by omega]

/-- Each new row is stored once, with indices above the current bound
deliberately left unspecified. -/
def build (V : Nat → Finset G) : Nat → Nat → Finset G
  | 0 => fun _ => {0}
  | n+1 =>
    let old := build V n
    let current := advance V old (n+1)
    fun i => if i=n+1 then current else old i

theorem stored {V : Nat → Finset G} (p : h≤n) :
    build V n h = build V h h := by
  induction n with
  | zero =>
    have : h=0 := by omega
    rw [this]
  | succ n ih =>
    by_cases t : h=n+1
    · rw [t]
    simp only [build,ite_eq_right t,ih (by omega)]

def table (e : Nat) (U : Nat → Finset G) (D : Finset G) :=
  build (inputs e U D)

theorem table_zero : x∈table e U D n 0 ↔ x=0 := by
  rw [table,stored (Nat.zero_le _),build,Finset.mem_singleton]

theorem table_next (p : h≤n) (q : 0<h) :
    x∈table e U D n h ↔
      ∃ i j, 0<i ∧ i+j=h ∧ ∃ a∈inputs e U D i, ∃ b∈table e U D n j, a+b=x := by
  cases h with
  | zero => omega
  | succ h =>
    unfold table
    rw [stored p]
    simp only [build,ite_true,mem_advance]
    constructor
    · rintro ⟨i,j,t,u,a,b,z,w,r⟩
      exact ⟨i,j,t,u,a,b,z,by rwa [stored (show j≤n by omega),←stored (show j≤h by omega)],r⟩
    rintro ⟨i,j,t,u,a,b,z,w,r⟩
    exact ⟨i,j,t,u,a,b,z,by rwa [stored (show j≤h by omega),←stored (show j≤n by omega)],r⟩

theorem table_sound (p : h≤n) (r : x∈table e U D n h) :
    Gen (view U) e (D:Set G) h x := by
  induction h using Nat.strong_induction_on generalizing x with
  | ind h ih =>
    by_cases q : 0<h
    · obtain ⟨i,j,t,g,a,b,z,w,rfl⟩ := (table_next p q).mp r
      have l := ih j (by omega) (by omega) w
      subst h
      rcases mem_inputs.mp b with u|⟨rfl,u⟩
      · exact .add (.given u) l
      exact .add (.scalar u) l
    have a : h=0 := by omega
    subst h
    rw [table_zero.mp r]
    exact .zero

theorem put (p : h+k≤n) (q : 0<h) (a : x∈inputs e U D h)
    (b : y∈table e U D n k) : x+y∈table e U D n (h+k) :=
  (table_next p (by omega)).mpr ⟨h,k,q,rfl,x,a,y,b,rfl⟩

theorem table_add (s : ∀ z∈U 0, z=0) (t : (D:Set G)⊆multiples G e)
    (g : Gen (view U) e (D:Set G) h x) (p : h+k≤n)
    (b : y∈table e U D n k) : x+y∈table e U D n (h+k) := by
  induction g generalizing k y with
  | zero => rwa [Nat.zero_add,zero_add]
  | @given i z a =>
    by_cases q : 0<i
    · exact put p q (mem_inputs.mpr (.inl a)) b
    have : i=0 := by omega
    subst i
    rwa [s _ a,Nat.zero_add,zero_add]
  | @scalar z a =>
    by_cases q : 0<e
    · exact put p q (mem_inputs.mpr (.inr ⟨rfl,a⟩)) b
    have : e=0 := by omega
    subst e
    rwa [scalar_zero (t a),Nat.zero_add,zero_add]
  | @add i j a c _ _ l r =>
    rw [Nat.add_assoc,add_assoc a c y]
    exact l (by omega) (r (by omega) b)

theorem table_spec (s : ∀ z∈U 0, z=0) (t : (D:Set G)⊆multiples G e) (p : h≤n) :
    view (table e U D n) h = Rows e (view U) D h := by
  ext x
  refine ⟨table_sound p,fun g => ?_⟩
  have a := table_add s t (k:=0) g (by simpa) (table_zero.mpr (rfl : (0:G)=0))
  rwa [Nat.add_zero,add_zero] at a

#print axioms mem_sums
#print axioms table_spec
end AbelianSpectra.Scalar.Run
