import StripResidues
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

/-!
# A sharp bound for recovery in a group with finite quotient by one period

The endpoint fibers may each contain many elements. On the integer
line the bound specializes to max C - |C| + 2 when min C = 0.
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip
universe u v w
variable {G : Type u} [AddCommGroup G] {C : Set G} {a x y z : G}
  {i j k L t q r : Nat} {U V : List G} {H : G →+ Int} {F : Type v} {R : G → F}

theorem split_inj {A : Type u} {B : Type w} {f : A → F} {g : B → F}
    (p : Function.Injective f) (l : Function.Injective g)
    (s : ∀ a b, f a ≠ g b) : Function.Injective (Sum.elim f g) := by
  rintro (a|b) (c|d) t
  · exact congrArg Sum.inl (p t)
  · exact False.elim (s a d t)
  · exact False.elim (s c b t.symm)
  · exact congrArg Sum.inr (l t)

theorem fin_inj (f : Nat → F) (n m : Nat)
    (b : ∀ i j : Fin n, i.val < j.val → f (j.val+m) ≠ f (i.val+m)) :
    Function.Injective fun i : Fin n => f (i.val+m) := by
  intro i j e
  rcases lt_trichotomy i.val j.val with t|t|t
  · exact False.elim (b i j t e.symm)
  · exact Fin.ext t
  · exact False.elim (b j i t e)

variable (o : Opt C a H x L U V t)
include o

/-- If the first right-hand letter has full height, use lengths 1 to t.
Otherwise use 2 to t+1. The latter choice keeps the sum strictly below
(t+1) times the endpoint height. -/
theorem Opt.window :
    ∃ m : Nat, ∀ j : Fin t,
      0<j.val+m ∧ j.val+m ≤ V.length ∧
      (2≤j.val+m ∨ H (part V (j.val+m))=H a) ∧
      H (part V (j.val+m)) < ((t:Int)+1)*H a := by
  have b := o.sizes.2
  have top := o.p.pos
  have le (i : Nat) (l : i≤t) : H (part V i)<((t:Int)+1)*H a := by
    have r := high_sum o.p.high (o.post_in (i:=i) (by omega))
    exact r.trans_lt (Int.mul_lt_mul_of_pos_right (by omega) top)
  by_cases full : H (part V 1)=H a
  · refine ⟨1,fun j => ⟨by omega,by omega,?_,le _ (by omega)⟩⟩
    by_cases c : j.val=0
    · exact .inr (by rwa [c])
    exact .inl (by omega)
  have small : H (part V 1)<H a := by
    have s := high_sum o.p.high (o.post_in (i:=1) (by omega))
    simpa only [Nat.cast_one,one_mul] using
      (show H (part V 1) < ((1:Nat):Int) * H a from lt_of_le_of_ne s (by simpa using full))
  refine ⟨2,fun j => ⟨by omega,by omega,.inl (by omega),?_⟩⟩
  by_cases z : j.val+2≤t
  · exact le _ z
  have w : j.val+2=t+1 := by omega
  obtain ⟨z,l,e⟩ := part_diff o.post (i:=1) (j:=t+1) (by omega) b
  rw [Nat.succ_sub_one] at l
  rw [w,e,map_add]
  linarith [high_sum o.p.high l]

theorem Opt.count_high [Fintype F] (ρ : Residues a H R)
    (s : V.length=L) (B : Finset G) (inc : ∀ y ∈ B, y∈C ∧ 0<H y) :
    B.card+(L-1) ≤ Fintype.card F := by
  let f := fun y : B => R y.val
  let g := fun i : Fin (L-1) => R (part V (i.val+2))
  have f₁ : Function.Injective f := by
    intro i j h
    obtain ⟨u,v⟩ := inc _ i.property
    obtain ⟨r,l⟩ := inc _ j.property
    have b := o.p.high _ u
    have c := o.p.high _ r
    exact Subtype.ext (color_inj o.p ρ (by omega) (by omega) h)
  have g₁ : Function.Injective g :=
    fin_inj (fun k => R (part V k)) (L-1) 2 (fun i j u => o.post_ne ρ (by omega) (by omega))
  have d (y : B) (i : Fin (L-1)) : f y ≠ g i := by
    obtain ⟨p,b⟩ := inc _ y.property
    exact Ne.symm (o.post_not_high ρ (by omega) (by omega) p b)
  have := Fintype.card_le_of_injective _ (split_inj f₁ g₁ d)
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] using this

theorem Opt.count_low [Fintype F] (ρ : Residues a H R)
    (s : V.length<L) (B : Finset G) (inc : ∀ y ∈ B, y∈C ∧ H y<H a) :
    B.card+(L-1) ≤ Fintype.card F := by
  obtain ⟨m,b⟩ := o.window
  let f := fun y : B => R y.val
  let g := fun i : Fin (U.length-1) => R (part U (i.val+2))
  let h := fun j : Fin t => R (part V (j.val+m))
  have f₁ : Function.Injective f := by
    intro i j e
    obtain ⟨p,d⟩ := inc _ i.property
    obtain ⟨q,r⟩ := inc _ j.property
    have z := o.p.low _ p
    have u := o.p.low _ q
    exact Subtype.ext (color_inj o.p ρ (by omega) (by omega) e)
  have g₁ : Function.Injective g :=
    fin_inj (fun k => R (part U k)) (U.length-1) 2
      (fun i j u => o.pre_ne ρ (by omega) (by omega))
  have h₁ : Function.Injective h :=
    fin_inj (fun k => R (part V k)) t m
      (fun i j u => o.post_ne ρ (b j).2.1 (by omega))
  have gh (i : Fin (U.length-1)) (j : Fin t) : g i ≠ h j :=
    o.cross_ne ρ (by omega) (b j).2.1 (b j).1 (b j).2.2.2
  have d (y : B) : ∀ i, f y ≠ Sum.elim g h i := by
    obtain ⟨p,c⟩ := inc _ y.property
    rintro (i|j)
    · exact Ne.symm (o.pre_not_low (i:=i.val+2) ρ (by omega) (by omega) p c)
    exact Ne.symm (o.post_not_low ρ s (b j).2.1 (b j).2.2.1 p c)
  have q := Fintype.card_le_of_injective _ (split_inj f₁ (split_inj g₁ h₁ gh) d)
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at q
  have := o.size
  have := o.sizes
  omega

omit o in
theorem count [Fintype F] (p : Band C a H) (ρ : Residues a H R) (g : Gap C a x L)
    (B₀ B₁ : Finset G) (l₀ : ∀ y ∈ B₀, y∈C ∧ H y<H a)
    (l₁ : ∀ y ∈ B₁, y∈C ∧ 0<H y) :
    min B₀.card B₁.card + (L-1) ≤ Fintype.card F := by
  obtain ⟨U,V,t,b⟩ := choices p g
  rcases lt_or_eq_of_le b.limit with s|s
  · have := b.count_low ρ s B₀ l₀
    omega
  · have := b.count_high ρ s B₁ l₁
    omega

omit o in
theorem recover [Fintype F] (p : Band C a H) (ρ : Residues a H R)
    (B₀ B₁ : Finset G) (l₀ : ∀ y ∈ B₀, y∈C ∧ H y<H a)
    (l₁ : ∀ y ∈ B₁, y∈C ∧ 0<H y)
    (b : Fintype.card F < min B₀.card B₁.card + k)
    (m : x ∈ Sums C (k+1)) (n : x+a ∈ Sums C (k+1)) :
    x ∈ Sums C k := by
  by_contra miss
  have g : Gap C a x (k+1) :=
    ⟨m,n,fun _ i r => miss (pad_zero p.left r (by omega))⟩
  exact Nat.not_le_of_lt b (count p ρ g B₀ B₁ l₀ l₁)

#print axioms count
#print axioms recover
end AbelianSpectra.Strip
