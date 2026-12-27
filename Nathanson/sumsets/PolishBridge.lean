import Diagonal
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-!
Comparison of the elementary coding with mathlib descriptive set
theory. Subsets of ℕ are viewed in Cantor space ℕ → Bool, with its
product topology and Borel sigma-algebra. A closed projection on
Baire space is equivalent to a mathlib AnalyticSet.
-/
set_option autoImplicit false
namespace Nathanson
open Topology Filter MeasureTheory
open ProductIntersections.Encoding

abbrev Cantor := Nat → Bool
abbrev Sequences := Nat → Nat

theorem small_cylinder {x : Sequences} {V : Set Sequences} (p : V ∈ 𝓝 x) :
    ∃ n, ∀ u, Agree n x u → u ∈ V := by
  obtain ⟨_,⟨z,n,rfl⟩,q,t⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Nat)).mem_nhds_iff.mp p
  rw [←PiNat.mem_cylinder_iff_eq.mp q] at t
  exact ⟨n,fun u e => t (PiNat.mem_cylinder_iff.mpr fun i k => (e i k).symm)⟩

theorem closed_pair {R : Sequences → Sequences → Prop} :
    ClosedPair R ↔ IsClosed {p : Sequences × Sequences | R p.1 p.2} := by
  rw [←isOpen_compl_iff]
  constructor
  · intro h
    apply isOpen_iff_forall_mem_open.mpr
    rintro ⟨x,y⟩ p
    obtain ⟨n,g⟩ := h x y p
    refine ⟨PiNat.cylinder x n ×ˢ PiNat.cylinder y n,?_,
      (PiNat.isOpen_cylinder _ _ _).prod (PiNat.isOpen_cylinder _ _ _),
      PiNat.self_mem_cylinder _ _,PiNat.self_mem_cylinder _ _⟩
    rintro ⟨u,v⟩ ⟨e,f⟩
    exact g u v (fun i l => (PiNat.mem_cylinder_iff.mp e i l).symm)
      (fun i l => (PiNat.mem_cylinder_iff.mp f i l).symm)
  · intro h x y p
    obtain ⟨U,a,V,b,g⟩ := mem_nhds_prod_iff.mp (h.mem_nhds (x:=(x,y)) p)
    obtain ⟨n,f⟩ := small_cylinder a
    obtain ⟨m,w⟩ := small_cylinder b
    exact ⟨n+m,fun u v e t => g (show (u,v) ∈ U ×ˢ V from
      ⟨f u (e.short (by omega)),w v (t.short (by omega))⟩)⟩

theorem analytic_iff (P : Sequences → Prop) :
    ProductIntersections.Encoding.Analytic P ↔ AnalyticSet {x | P x} := by
  constructor
  · rintro ⟨R,c,f⟩
    have eq : {x | P x} = Prod.fst '' {p : Sequences × Sequences | R p.1 p.2} := by
      ext x
      constructor
      · intro t
        obtain ⟨y,b⟩ := (f x).mp t
        exact ⟨(x,y),b,rfl⟩
      · rintro ⟨⟨u,v⟩,r,rfl⟩
        exact (f _).mpr ⟨v,r⟩
    rw [eq]
    exact (closed_pair.mp c).analyticSet.image_of_continuous continuous_fst
  · intro p
    rw [MeasureTheory.AnalyticSet] at p
    rcases p with zero|⟨f,c,e⟩
    · refine ⟨fun _ _ => False,fun _ _ _ => ⟨0,fun _ _ _ _ => id⟩,fun x => ?_⟩
      have no : ¬ P x := fun t => (show x ∈ (∅ : Set Sequences) by rw [← zero]; exact t)
      simp [no]
    refine ⟨fun x y => x=f y,closed_pair.mpr (isClosed_eq continuous_fst (c.comp continuous_snd)),?_⟩
    intro x
    change x ∈ {z | P z} ↔ ∃ y, x=f y
    rw [←e,Set.mem_range]
    exact exists_congr fun y => eq_comm

def binary (x : Sequences) : Cantor := fun n => decide (x n ≠ 0)
def readBits (u : Cantor) : Nat → Prop := fun n => u n = true

theorem binary_continuous : Continuous binary := by
  apply continuous_pi
  intro n
  have k : Continuous (fun j : Nat => decide (j ≠ 0)) := continuous_of_discreteTopology
  exact k.comp (continuous_apply n)

theorem binary_read (x : Sequences) : readBits (binary x) = bits x :=
  funext fun i => by apply propext; simp [binary,readBits,bits]

theorem binary_surj : Function.Surjective binary := by
  intro u
  refine ⟨fun n => if u n then 1 else 0,funext fun n => ?_⟩
  cases e : u n <;> simp [binary,e]

def asCantor (P : (Nat → Prop) → Prop) : Set Cantor := {u | P (readBits u)}

theorem cantor_equivalence (P : (Nat → Prop) → Prop) :
    SpectrumAnalytic P ↔ AnalyticSet (asCantor P) := by
  unfold SpectrumAnalytic
  rw [analytic_iff]
  have eq : {x | P (bits x)} = binary ⁻¹' asCantor P := by
    ext x
    change P (bits x) ↔ P (readBits (binary x))
    rw [binary_read]
  rw [eq]
  constructor
  · intro h
    have e := h.image_of_continuous binary_continuous
    rwa [Set.image_preimage_eq _ binary_surj] at e
  exact fun h => h.preimage binary_continuous

theorem continuous_decision {F : Sequences → Nat → Prop}
    (p : ∀ n x y, Agree n x y → (F x n ↔ F y n)) :
    ∃ f : Sequences → Cantor, Continuous f ∧ ∀ x, readBits (f x)=F x := by
  classical
  let f : Sequences → Cantor := fun x n => decide (F x n)
  refine ⟨f,continuous_pi fun n => continuous_iff_continuousAt.mpr fun x => ?_,
    fun x => funext fun i => by apply propext; simp [readBits,f]⟩
  apply (continuousAt_const (y:=f x n)).congr
  apply eventuallyEq_iff_exists_mem.mpr
  refine ⟨PiNat.cylinder x n,(PiNat.isOpen_cylinder _ _ _).mem_nhds
    (PiNat.self_mem_cylinder _ _),?_⟩
  intro y e
  have k := p n x y (fun i t => (PiNat.mem_cylinder_iff.mp e i t).symm)
  change f x n = f y n
  simp [f,k]

theorem hard_standard {P : (Nat → Prop) → Prop} (d : Hard P)
    (A : Set Sequences) (p : AnalyticSet A) :
    ∃ f : Sequences → Cantor, Continuous f ∧ A = f ⁻¹' asCantor P := by
  obtain ⟨F,t,w⟩ := d (fun x => x ∈ A) ((analytic_iff _).mpr p)
  obtain ⟨f,c,e⟩ := continuous_decision t
  refine ⟨f,c,Set.ext fun x => ?_⟩
  change x ∈ A ↔ P (readBits (f x))
  rw [e]
  exact w x

theorem nonmeasurable {P : (Nat → Prop) → Prop} (d : Hard P) : ¬ MeasurableSet (asCantor P) := by
  intro m
  have u := m.compl.preimage binary_continuous.measurable
  apply d.complement
  apply (analytic_iff _).mpr
  have eq : {x | ¬ P (bits x)} = binary ⁻¹' (asCantor P)ᶜ := by
    ext x
    change (¬ P (bits x)) ↔ (¬ P (readBits (binary x)))
    rw [binary_read]
  rw [eq]
  exact u.analyticSet

#print axioms closed_pair
#print axioms analytic_iff
#print axioms cantor_equivalence
#print axioms hard_standard
#print axioms nonmeasurable
end Nathanson
