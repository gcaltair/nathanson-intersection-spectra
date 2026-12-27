import StripStructure
import ScalarPrefix
import Mathlib.Data.Fintype.Prod

/-!
# Integer groups, with or without an auxiliary finite coordinate
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip
universe u v
variable {G : Type u} [AddCommGroup G] {C : Set G} {a x : G}
  {i j k h n : Nat} {H : G →+ Int} {F : Type v} {R : G → F}

theorem modulus_zero (H : G →+ Int) (a : G) (p : 0 < H a) : Modulus G 0 := by
  refine ⟨(Set.finite_singleton (0:G)).subset ?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact zero_nsmul x
  intro m f
  apply zero_dvd_iff.mpr
  by_contra e
  have inj : Function.Injective fun n : Nat => m • n • a := by
    intro i j h
    have t := congrArg H h
    simp only [map_nsmul,nsmul_eq_mul] at t
    exact Int.natCast_inj.mp (mul_right_cancel₀ p.ne' (Int.eq_of_mul_eq_mul_left (by omega) t))
  exact Set.infinite_range_of_injective inj (f.subset (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n • a,rfl⟩))

theorem cutoff [Fintype F] (p : Band C a H) (ρ : Residues a H R)
    (B₀ B₁ : Finset G) (l₀ : ∀ y ∈ B₀, y∈C ∧ H y<H a)
    (l₁ : ∀ y ∈ B₁, y∈C ∧ 0<H y)
    (w : 2≤n) (b : Fintype.card F < min B₀.card B₁.card + n) :
    Cutoff C 0 n := by
  refine ⟨w,Nat.zero_le _,?_⟩
  intro k l x r
  exact recover p ρ B₀ B₁ l₀ l₁ (by omega)
    (by simpa only [add_zero] using r 0 p.left) (r a p.right)

def residue (d : Int) (p : 0<d) (z : Int) : Fin d.toNat :=
  ⟨(z%d).toNat,(Int.toNat_lt_toNat p).mpr (Int.emod_lt_of_pos _ p)⟩

theorem div_step {d : Int} (p : 0<d) {x y : Int} (l : y≤x)
    (r : residue d p x = residue d p y) :
    ∃ n : Nat, x=y+(n:Int)*d ∧ x/d=y/d+(n:Int) := by
  let n := (x/d-y/d).toNat
  have w := Int.ediv_le_ediv p l
  have t : x/d=y/d+(n:Int) := by unfold n; omega
  have u : (x%d).toNat=(y%d).toNat := congrArg Fin.val r
  have v : x%d=y%d := by
    have := Int.emod_nonneg x p.ne'
    have := Int.emod_nonneg y p.ne'
    omega
  refine ⟨n,?_,t⟩
  have f := Int.emod_add_mul_ediv x d
  rw [v,t] at f
  linarith [Int.emod_add_mul_ediv y d]

theorem ordinary {d : Int} (p : 0<d) :
    Residues d (AddMonoidHom.id Int) (residue d p) := by
  intro x y r l
  obtain ⟨n,f,_⟩ := div_step p l r
  exact ⟨n,by rwa [nsmul_eq_mul]⟩

section
variable {T : Type u} [AddCommGroup T]

def color (a : Int × T) (p : 0<a.1) (x : Int × T) : Fin a.1.toNat × T :=
  (residue a.1 p x.1, x.2 - (x.1/a.1) • a.2)

theorem colored (a : Int × T) (p : 0<a.1) :
    Residues a (AddMonoidHom.fst Int T) (color a p) := by
  intro x y r l
  have e : x.2 - (x.1/a.1) • a.2 = y.2 - (y.1/a.1) • a.2 := congrArg Prod.snd r
  obtain ⟨n,b,q⟩ := div_step p (x:=x.1) (y:=y.1) l (congrArg Prod.fst r)
  refine ⟨n,Prod.ext ?_ ?_⟩
  · rwa [Prod.fst_add,Prod.smul_fst,nsmul_eq_mul]
  · rw [Prod.snd_add,Prod.smul_snd]
    rw [q,add_zsmul,natCast_zsmul] at e
    exact sub_eq_iff_eq_add.mp (by
      rw [sub_add_eq_sub_sub,sub_right_comm] at e
      exact sub_left_inj.mp e)

theorem rank_one [Fintype T] {C : Set (Int × T)} {a x : Int × T}
    (m : 0∈C) (g : a∈C) (p : 0<a.1) (l : ∀ c∈C, 0≤c.1 ∧ c.1≤a.1)
    (B₀ B₁ : Finset (Int × T))
    (l₀ : ∀ y ∈ B₀, y∈C ∧ y.1<a.1) (l₁ : ∀ y ∈ B₁, y∈C ∧ 0<y.1)
    (b : a.1.toNat * Fintype.card T < min B₀.card B₁.card + h) :
    x ∈ Sums C h ↔ x ∈ Reach C ∧ h • a-x ∈ Reach (Flip a C) :=
  structure_theorem ⟨m,g,p,fun _ t => (l _ t).1,fun _ t => (l _ t).2⟩ (colored a p)
    B₀ B₁ l₀ l₁ (by simpa only [Fintype.card_prod,Fintype.card_fin] using b)
end

section
variable {A : Finset Int} {d x : Int}

def onset (A : Finset Int) (d : Int) := d.toNat+2-A.card

theorem integer_data (m : 0∈A) (g : d∈A) (p : 0<d) (l : ∀ y∈A, 0≤y ∧ y≤d)
    (w : onset A d ≤ h) :
    Band (A : Set Int) d (AddMonoidHom.id Int) ∧
    (∀ y ∈ A.erase d, y∈(A : Set Int) ∧ y<d) ∧
    (∀ y ∈ A.erase 0, y∈(A : Set Int) ∧ 0<y) ∧
    Fintype.card (Fin d.toNat)<min (A.erase d).card (A.erase 0).card + h := by
  refine ⟨⟨m,g,p,fun y q => (l y q).1,fun y q => (l y q).2⟩,?_,?_,?_⟩
  · intro y q
    obtain ⟨n,t⟩ := Finset.mem_erase.mp q
    exact ⟨t,lt_of_le_of_ne (l y t).2 n⟩
  · intro y q
    obtain ⟨n,t⟩ := Finset.mem_erase.mp q
    exact ⟨t,lt_of_le_of_ne (l y t).1 (Ne.symm n)⟩
  · rw [Fintype.card_fin,Finset.card_erase_of_mem g,Finset.card_erase_of_mem m]
    unfold onset at w
    omega

/-- The integer structure threshold of Granville and Walker, without
any need to normalize the gcd when stated via the endpoint monoids. -/
theorem integer_structure (m : 0∈A) (g : d∈A) (p : 0<d) (l : ∀ y∈A, 0≤y ∧ y≤d)
    (w : onset A d ≤ h) :
    x ∈ Sums (A : Set Int) h ↔ x ∈ Reach (A : Set Int) ∧
      h • d-x ∈ Reach (Flip d (A : Set Int)) := by
  obtain ⟨b,l₀,l₁,t⟩ := integer_data m g p l w
  exact structure_theorem b (ordinary p) _ _ l₀ l₁ t

theorem integer_cutoff (m : 0∈A) (g : d∈A) (p : 0<d) (l : ∀ y∈A, 0≤y ∧ y≤d) :
    Cutoff (A : Set Int) 0 (max 2 (onset A d)) := by
  obtain ⟨b,l₀,l₁,t⟩ := integer_data m g p l (le_max_right 2 (onset A d))
  exact cutoff b (ordinary p) _ _ l₀ l₁ (le_max_left _ _) t

end

#print axioms rank_one
#print axioms integer_structure
#print axioms integer_cutoff
end AbelianSpectra.Strip
