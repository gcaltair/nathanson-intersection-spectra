import UniversalConstruction

/-!
A refinement of the construction. At each failed order exactly one
additional product persists. An ordinary letter of the core forces the
product of the first coordinates back into the ordinary ball. Thus a
persistent exceptional product must have both marks equal to zero.
-/
set_option autoImplicit false
namespace UniversalCore
open AbelianSpectra
universe u

variable {G : Type u} [Group G] {C : Set G} {D : Set Marks}
  {h k q n : Nat} {x y : Tagged G} {v : Nat → G} {X : Nat → Prop}

def Marked (C : Set G) (D : Set Marks) (v : Nat → G) (X : Nat → Prop)
    (q h : Nat) (z : Tagged G) :=
  ∃ k : Nat, ∃ a b : ℤ, z.1 ∈ Row C v X k ∧ (a,b) ∈ Sums D h ∧
    first z - a + k = h ∧ (2:ℤ)^q ∣ second z-b ∧
    (3:ℤ)^q ∣ (second z-b)-(first z-a) ∧
    ((0 < k ∧ z.1 ∈ Ball C k) ∨ (a=0 ∧ b=0))

theorem marked_mul (t : Traps C v) (p : Marked C D v X q h x)
    (r : Marked C D v X q k y) : Marked C D v X q (h+k) (x*y) := by
  obtain ⟨i,a,b,g,u,mi,m2,m3,o⟩ := p
  obtain ⟨j,c,d,s,w,nj,n2,n3,z⟩ := r
  refine ⟨i+j,a+c,b+d,row_mul t g s,sum_add u w,?_,?_,?_,?_⟩
  · rw [first_mul]
    omega
  · rw [second_mul,show second x+second y-(b+d)=(second x-b)+(second y-d) by omega]
    exact dvd_add m2 n2
  · rw [first_mul,second_mul,show second x+second y-(b+d)-(first x+first y-(a+c)) =
      (second x-b-(first x-a))+(second y-d-(first y-c)) by omega]
    exact dvd_add m3 n3
  · rcases o with ⟨pos,f⟩ | ⟨rfl,rfl⟩
    · left
      refine ⟨by omega,?_⟩
      change x.1 * y.1 ∈ Ball C (i+j)
      rcases s with s | ⟨l,_,e⟩
      · exact ball_mul f s
      · rw [e]
        exact ordinary_left t f pos.ne' l
    rcases z with ⟨pos,f⟩ | ⟨rfl,rfl⟩
    · left
      refine ⟨by omega,?_⟩
      change x.1 * y.1 ∈ Ball C (i+j)
      rcases g with g | ⟨l,_,e⟩
      · exact ball_mul g f
      · rw [e]
        exact ordinary_right t l f pos.ne'
    · exact .inr ⟨rfl,rfl⟩

theorem marked_letter (zero : 0 ∈ D) (p : x ∈ Stage C D v X q) :
    Marked C D v X q 1 x := by
  rcases p with s | r
  · refine ⟨1,first x,second x,.inl (ball_one.mpr s.1),sum_one.mpr s.2,
      ?_,?_,?_,.inl ⟨by omega,ball_one.mpr s.1⟩⟩
    · omega
    · rw [sub_self]; exact dvd_zero _
    · rw [sub_self,sub_self]; exact dvd_zero _
  · have p' : x ∈ Stage C {0} v X q := .inr r
    obtain ⟨k,a,b,g,u,m,d,e⟩ := cert_letter (Set.mem_singleton _) p'
    have t : (a,b) = (0:Marks) := sum_one.mp u
    exact ⟨k,a,b,g,sum_one.mpr (t.symm ▸ zero),m,d,e,
      .inr ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩⟩

theorem marked_word (t : Traps C v) (zero : 0 ∈ D)
    (p : x ∈ Ball (Stage C D v X q) h) : Marked C D v X q h x := by
  induction h generalizing x with
  | zero =>
    rw [ball_zero.mp p]
    refine ⟨0,0,0,.inl (ball_zero.mpr rfl),sums_zero _,rfl,?_,?_,.inr ⟨rfl,rfl⟩⟩
    · change (2:ℤ)^q ∣ 0
      exact dvd_zero _
    · change (3:ℤ)^q ∣ 0
      exact dvd_zero _
  | succ h ih =>
    obtain ⟨a,u,b,r,rfl⟩ := ball_right.mp p
    exact marked_mul t (ih u) (marked_letter zero r)

/-- The extra product, when present, is unique and depends only on the
order. No auxiliary-coordinate translates of it persist. -/
theorem exact_stage (t : Traps C v) (f : D.Finite) (zero : 0 ∈ D) :
    (∀ q, x ∈ Ball (Stage C D v X q) h) ↔
      x ∈ Ball (Core C D) h ∨ 2 ≤ h ∧ ¬ X h ∧ x = stamp (v h) 0 0 := by
  constructor
  · intro p
    obtain ⟨q,u⟩ := separate (sums_finite f h) (first x) (second x)
    obtain ⟨k,a,b,g,w,c,r,d,s⟩ := marked_word t zero (p q)
    obtain ⟨a',b'⟩ := u q (Nat.le_refl _) a b w r d
    have eq : k=h := by omega
    subst k
    have marks : (first x,second x) ∈ Sums D h := by rwa [a',b']
    rcases s with ⟨_,l⟩ | ⟨rfl,rfl⟩
    · exact .inl (core_ball l marks)
    rcases g with g | ⟨l,m,e⟩
    · exact .inl (core_ball g marks)
    · right
      refine ⟨l,m,?_⟩
      exact (stamp_eq x).symm.trans (congrArg₂ Prod.mk e
        (congrArg Multiplicative.ofAdd (Prod.ext a' b')))
  · rintro (u | ⟨l,m,rfl⟩)
    · exact fun _ => ball_mono (fun _ z => .inl z) u
    · exact lower C D v l m

#print axioms exact_stage
end UniversalCore
