import AnalyticDefinitions

/-!
Diagonalization, with the closed-projection definition of analytic.
No external theorem on the hierarchy is needed.
-/
set_option autoImplicit false
namespace ProductIntersections.Encoding

def entry (u v : List Nat) := code (num u) (num v)

theorem entry_inj {u v s t : List Nat} (e : entry u v = entry s t) : u = s ∧ v = t :=
  ⟨num_injective (code_inj e).1,num_injective (code_inj e).2⟩

def U (a x : Baire) := ∃ y : Baire, ∀ n, a (entry (cut x n) (cut y n)) ≠ 0

theorem universal {P : Family Baire} (b : Analytic P) : ∃ a, ∀ x, P x ↔ U a x := by
  classical
  obtain ⟨T,t⟩ := analytic_iff_prefix.mp b
  let a : Baire := fun i => if ∃ u v, entry u v = i ∧ T u v then 1 else 0
  have f (u v : List Nat) : a (entry u v) ≠ 0 ↔ T u v := by
    unfold a
    split
    · rename_i w
      obtain ⟨p,q,e,s⟩ := w
      obtain ⟨rfl,rfl⟩ := entry_inj e
      exact ⟨fun _ => s,fun _ => Nat.one_ne_zero⟩
    · rename_i w
      exact ⟨fun h => False.elim (h rfl),fun t => False.elim (w ⟨u,v,rfl,t⟩)⟩
  refine ⟨a,fun x => ?_⟩
  rw [t x]
  exact exists_congr fun y => forall_congr' fun n => (f (cut x n) (cut y n)).symm

def diagonal (x : Baire) := U x x

theorem diagonal_analytic : Analytic diagonal := by
  refine ⟨fun x y => ∀ n, x (entry (cut x n) (cut y n)) ≠ 0,?_,fun _ => Iff.rfl⟩
  intro x y h
  obtain ⟨n,e⟩ := Classical.not_forall.mp h
  let i := entry (cut x n) (cut y n)
  refine ⟨n+i+1,fun u v a b p => e ?_⟩
  have t := p n
  rw [←cut_congr (a.short (show n ≤ n+i+1 by omega)),
      ←cut_congr (b.short (show n ≤ n+i+1 by omega))] at t
  change x i ≠ 0
  rw [a i (by omega)]
  exact t

theorem diagonal_complement : ¬ Analytic (fun x => ¬ diagonal x) := by
  intro h
  obtain ⟨a,f⟩ := universal h
  have k : ¬ diagonal a ↔ diagonal a := f a
  have no : ¬ diagonal a := fun d => (k.mpr d) d
  exact no (k.mp no)

theorem diagonal_nonBorel : ¬ Borel diagonal := fun h => diagonal_complement h.both.2

def PreservesPrefixes (f : Baire → Baire) :=
  ∀ n x y, Agree n x y → Agree n (f x) (f y)

theorem Analytic.pull {P : Family Baire} (p : Analytic P)
    {f : Baire → Baire} (e : PreservesPrefixes f) : Analytic (fun x => P (f x)) := by
  obtain ⟨R,r,w⟩ := p
  refine ⟨fun x y => R (f x) y,?_,fun x => w (f x)⟩
  intro x y h
  obtain ⟨n,g⟩ := r (f x) y h
  exact ⟨n,fun u v a b => g (f u) v (e n x u a) b⟩

def bits (x : Baire) : Family Nat := fun h => x h ≠ 0

def SpectrumAnalytic (P : Family (Family Nat)) := Analytic (fun x => P (bits x))

def SpectrumBorel (P : Family (Family Nat)) := Borel (fun x => P (bits x))

/-- Even the bit of order n is fixed by inputs with indices strictly below n. -/
def Reduces (P : Family Baire) (R : Family (Family Nat)) :=
  ∃ F : Baire → Family Nat, (∀ n x y, Agree n x y → (F x n ↔ F y n)) ∧
    ∀ x, P x ↔ R (F x)

def Hard (R : Family (Family Nat)) := ∀ P : Family Baire, Analytic P → Reduces P R

def Complete (R : Family (Family Nat)) := SpectrumAnalytic R ∧ Hard R

variable {R : Family (Family Nat)}

theorem Hard.complement (d : Hard R) : ¬ SpectrumAnalytic (fun X => ¬ R X) := by
  classical
  intro a
  obtain ⟨F,p,e⟩ := d diagonal diagonal_analytic
  let f : Baire → Baire := fun x i => if F x i then 1 else 0
  have fact (x : Baire) : bits (f x) = F x := by
    funext i
    apply propext
    simp [bits,f]
  have s : PreservesPrefixes f := by
    intro n x y h i u
    unfold f
    rw [p i x y (h.short (by omega))]
  apply diagonal_complement
  apply (Analytic.pull a s).congr
  intro x
  change (¬ R (bits (f x))) ↔ ¬ diagonal x
  rw [fact,e]

theorem Hard.nonBorel (d : Hard R) : ¬ SpectrumBorel R :=
  fun b => d.complement (Borel.both b).2

#print axioms diagonal_nonBorel
#print axioms Hard.complement
#print axioms Hard.nonBorel
end ProductIntersections.Encoding
