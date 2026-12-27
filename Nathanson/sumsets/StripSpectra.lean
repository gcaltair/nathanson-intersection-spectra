import StripExamples
import ScalarFree

/-!
# Direct finite criteria in rank one
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip
open Scalar Nathanson
universe u v w
variable {G : Type u} [AddCommGroup G] {C : Set G} {a : G}
  {n : Nat} {H : G →+ Int} {F : Type w} {R : G → F}

def Rule (C : Set G) (N : Nat) : Set (Set Nat) :=
  {X | InitialTail (fun h => h∈X) N ∧ FreeTest C N (X∩upto N)}

theorem criterion [Infinite G] (Q : Type v) [Infinite Q] (m : Modulus G 0)
    (f : C.Finite) (z : 0∈C) (t : Cutoff C 0 n) :
    SumH Q C=Rule C n ∧ SumHstar C=Rule C n :=
  ⟨Set.ext fun X => (pure_both Q m f z t X).1,Set.ext fun X => (pure_both Q m f z t X).2⟩

theorem band_rule [Fintype F] [Infinite G] (Q : Type v) [Infinite Q]
    (f : C.Finite) (p : Band C a H) (ρ : Residues a H R)
    (B₀ B₁ : Finset G) (l₀ : ∀ y ∈ B₀, y∈C ∧ H y<H a)
    (l₁ : ∀ y ∈ B₁, y∈C ∧ 0<H y)
    (w : 2≤n) (b : Fintype.card F < min B₀.card B₁.card + n) :
    SumH Q C=Rule C n ∧ SumHstar C=Rule C n :=
  criterion Q (modulus_zero H a p.pos) f p.left (cutoff p ρ B₀ B₁ l₀ l₁ w b)

theorem rank_one_rule {T : Type u} [AddCommGroup T] [Fintype T]
    (Q : Type v) [Infinite Q] {C : Set (Int × T)} {a : Int × T}
    (f : C.Finite) (m : 0∈C) (g : a∈C) (p : 0<a.1) (l : ∀ c∈C, 0≤c.1 ∧ c.1≤a.1)
    (B₀ B₁ : Finset (Int × T))
    (l₀ : ∀ y ∈ B₀, y∈C ∧ y.1<a.1) (l₁ : ∀ y ∈ B₁, y∈C ∧ 0<y.1)
    (w : 2≤n) (b : a.1.toNat * Fintype.card T < min B₀.card B₁.card + n) :
    SumH Q C=Rule C n ∧ SumHstar C=Rule C n :=
  band_rule Q f ⟨m,g,p,fun _ t => (l _ t).1,fun _ t => (l _ t).2⟩ (colored a p)
    B₀ B₁ l₀ l₁ w (by simpa only [Fintype.card_prod,Fintype.card_fin] using b)

theorem integer_rule (Q : Type v) [Infinite Q] {A : Finset Int} {d : Int}
    (m : 0∈A) (g : d∈A) (p : 0<d) (l : ∀ y∈A, 0≤y ∧ y≤d) :
    SumH Q (A : Set Int)=Rule (A : Set Int) (max 2 (onset A d)) ∧
    SumHstar (A : Set Int)=Rule (A : Set Int) (max 2 (onset A d)) :=
  criterion Q (modulus_zero (AddMonoidHom.id Int) d p) A.finite_toSet m (integer_cutoff m g p l)

#print axioms rank_one_rule
#print axioms integer_rule
end AbelianSpectra.Strip
