import PrescribedCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Same finite core, different attainable spectra

The core is a ten-point binary configuration inside (ℤ/8ℤ)⁵. In a single infinite
abelian group we embed this finite group in two ways. For the first copy,
success at 3 forces success at 2. For the second copy, every positive
order except 2 can succeed simultaneously. We also compare the same core
as a direct factor with different complementary factors.
-/

set_option autoImplicit false
namespace AbelianSpectra.Example
universe u

section

abbrev K := Fin 5 → ZMod 8
abbrev Bit := ZMod 8

def bit (b : Bool) : Bit := if b then 1 else 0

def idNumber (n : Fin 10) : Nat :=
  match n.val with
  | 0 => 0
  | 1 => 4
  | 2 => 7
  | 3 => 10
  | 4 => 15
  | 5 => 17
  | 6 => 19
  | 7 => 26
  | 8 => 28
  | _ => 29

def cells (n : Fin 10) (i : Fin 5) := (idNumber n).testBit i.val
def vec (n : Fin 10) : K := fun i => bit (cells n i)
def ones : K := fun _ => 1

def triple (n : Fin 10) : Fin 10 × Fin 10 × Fin 10 :=
  match n.val with
  | 0 => (5, 3, 1)
  | 1 => (8, 2, 0)
  | 2 => (6, 4, 1)
  | 3 => (7, 4, 0)
  | 4 => (9, 3, 2)
  | 5 => (9, 6, 0)
  | 6 => (7, 5, 2)
  | 7 => (8, 6, 3)
  | 8 => (9, 7, 1)
  | _ => (8, 5, 4)

set_option maxHeartbeats 1500000 in
theorem vector_gap : ∀ n m : Fin 10, ∃ i, vec n i + vec m i ≠ ones i := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem vector_absorbs : ∀ n i, ones i + vec n i =
    vec (triple n).1 i + vec (triple n).2.1 i + vec (triple n).2.2 i := by decide +kernel

theorem vector_pair : ∀ i, ones i + ones i =
    vec 2 i + vec 0 i + (vec 9 i + vec 7 i) := by decide +kernel

theorem vector_zero : ∀ i, vec 0 i = 0 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem distinct : ∀ n m : Fin 10, n ≠ m → ∃ i, vec n i ≠ vec m i := by decide +kernel

variable (H : Type u) [AddCommGroup H]

def letter (n : Fin 10) : K × H := (vec n,0)
def Core : Set (K × H) := Set.range (letter H)
def target : K × H := (ones,0)

theorem ten_letters : Function.Injective (letter H) := by
  intro n m e
  apply Classical.byContradiction
  intro u
  obtain ⟨i,r⟩ := distinct n m u
  exact r (congrArg (fun t => t.1 i) e)

theorem core_zero : 0 ∈ Core H :=
  ⟨0,Prod.ext (funext vector_zero) rfl⟩

theorem basic (n : Fin 10) : letter H n ∈ Sums (Core H) 1 :=
  sum_one.mpr ⟨n,rfl⟩

theorem gap : target H ∉ Sums (Core H) 2 := by
  intro w
  obtain ⟨_,⟨i,rfl⟩,x,p,t⟩ := sum_succ.mp w
  obtain ⟨j,rfl⟩ := sum_one.mp p
  obtain ⟨k,n⟩ := vector_gap i j
  exact n (congrArg (fun t => t.1 k) t)

theorem absorbs (z : K × H) (p : z ∈ Core H) : target H+z ∈ Sums (Core H) 3 := by
  obtain ⟨i,rfl⟩ := p
  have eq : target H + letter H i =
      letter H (triple i).1 + letter H (triple i).2.1 + letter H (triple i).2.2 := by
    apply Prod.ext
    · exact funext (vector_absorbs i)
    · simp [letter,target]
  rw [eq]
  exact sum_add (sum_add (basic H _) (basic H _)) (basic H _)

theorem pair : target H + target H ∈ Sums (Core H) 4 := by
  have eq : target H + target H =
      letter H 2 + letter H 0 + (letter H 9 + letter H 7) := by
    apply Prod.ext
    · exact funext vector_pair
    · simp [letter,target]
  rw [eq]
  exact sum_add (sum_add (basic H _) (basic H _)) (sum_add (basic H _) (basic H _))

end

section

theorem majority : ∀ (r : Bit) (c a b d : Bool),
    r+r+bit c = bit a + (bit b+bit d) →
      ((r+r=bit c+bit c) →
        r+r=bit a+bit a ∧ r+r=bit b+bit b ∧ r+r=bit d+bit d) ∧
      (r+r=bit a+bit a ∨ r+r=bit b+bit b ∨ r+r=bit d+bit d) := by decide +kernel

theorem doubled : ∀ a b c d t : Bool,
    (bit a+(bit b+bit c))+(bit a+(bit b+bit c)) =
      (bit d+bit t)+(bit d+bit t) → bit a+(bit b+bit c)=bit d+bit t := by decide +kernel

variable {H : Type u} [AddCommGroup H] {x y : K × H}

theorem two (p : x ∈ Sums (Core H) 2) : ∃ i j, x = letter H i+letter H j := by
  obtain ⟨_,⟨i,rfl⟩,z,q,rfl⟩ := sum_succ.mp p
  obtain ⟨j,rfl⟩ := sum_one.mp q
  exact ⟨i,j,rfl⟩

theorem three (p : x ∈ Sums (Core H) 3) : ∃ i j k, x = letter H i+(letter H j+letter H k) := by
  obtain ⟨_,⟨i,rfl⟩,z,q,rfl⟩ := sum_succ.mp p
  obtain ⟨j,k,rfl⟩ := two q
  exact ⟨i,j,k,rfl⟩

theorem two_three (p : x ∈ Sums (Core H) 3) (q : y ∈ Sums (Core H) 2)
    (e : x+x = y+y) : x=y := by
  obtain ⟨a,b,c,rfl⟩ := three p
  obtain ⟨d,t,rfl⟩ := two q
  apply Prod.ext
  · funext i
    exact doubled (cells a i) (cells b i) (cells c i) (cells d i) (cells t i)
      (congrArg (fun z => z.1 i) e)
  · simp [letter]

def Shadow (x : K × H) : Prop := ∀ z ∈ Core H, x+z ∈ Sums (Core H) 3

theorem Shadow.triple (p : Shadow x) : x ∈ Sums (Core H) 3 := by
  simpa using p 0 (core_zero H)

theorem Shadow.even (p : Shadow x) (e : x ∈ multiples (K × H) 2) :
    ∃ c ∈ Core H, x = c+c := by
  let matchAt := fun n : Fin 10 => {i | x.1 i = vec n i+vec n i}
  obtain ⟨n,t⟩ := Set.Finite.exists_maximalFor matchAt Set.univ Set.finite_univ
    (Set.univ_nonempty : (Set.univ : Set (Fin 10)).Nonempty)
  have max : ∀ j, matchAt n ⊆ matchAt j → matchAt j ⊆ matchAt n :=
    fun j u => t.2 (Set.mem_univ j) u
  obtain ⟨a,b,d,v⟩ := three (p _ ⟨n,rfl⟩)
  obtain ⟨r,eq⟩ := e
  change (2:Nat) • r = x at eq
  rw [two_nsmul] at eq
  have each : ∀ i, (i ∈ matchAt n → i ∈ matchAt a ∧ i ∈ matchAt b ∧ i ∈ matchAt d) ∧
      (i ∈ matchAt a ∨ i ∈ matchAt b ∨ i ∈ matchAt d) := by
    intro i
    have ec : x.1 i = r.1 i+r.1 i := congrArg (fun z => z.1 i) eq.symm
    have t : x.1 i+vec n i = vec a i+(vec b i+vec d i) :=
      congrArg (fun z => z.1 i) v
    rw [ec] at t
    simp only [matchAt,Set.mem_ofPred_eq,ec]
    exact majority (r.1 i) (cells n i) (cells a i) (cells b i) (cells d i) t
  have s₁ := max a (fun i z => ((each i).1 z).1)
  have s₂ := max b (fun i z => ((each i).1 z).2.1)
  have s₃ := max d (fun i z => ((each i).1 z).2.2)
  refine ⟨letter H n,⟨n,rfl⟩,?_⟩
  apply Prod.ext
  · funext i
    exact (each i).2.elim (fun p => s₁ p) (fun t => t.elim (fun p => s₂ p) (fun p => s₃ p))
  · obtain ⟨_,_,_,e⟩ := three p.triple
    rw [e]
    simp [letter]

theorem forces_two (m : Modulus (K × H) 2) {X : Nat → Prop}
    (a : ProductIntersections.InFamily (additive (K × H)) (fun z => z ∈ Core H) X)
    (g : X 3) : X 2 := by
  obtain ⟨_,_,A,r⟩ := evidence_of_original a
  have shadow : ∀ y ∈ Persistent A 2, Shadow y := by
    intro y p z u
    apply ((r.orders 3 (by omega)).mp g _).mp
    exact fun q => sum_add (p q) (sum_one.mpr ((r.core z).mp u q))
  obtain ⟨q,t⟩ := r.residues m
  apply (r.orders 2 (by omega)).mpr
  intro z
  refine ⟨?_,fun u => r.lift u⟩
  intro w
  obtain ⟨a,pa,b,pb,s⟩ := sum_succ.mp (w q)
  obtain ⟨c,u,ec⟩ := (shadow _ (t a pa)).even ⟨a,rfl⟩
  obtain ⟨d,v,ed⟩ := (shadow _ (t b (sum_one.mp pb))).even ⟨b,rfl⟩
  have y : c+d ∈ Sums (Core H) 2 := sum_add (sum_one.mpr u) (sum_one.mpr v)
  have eq : z+z=(c+d)+(c+d) := by
    rw [← s,show a+b+(a+b)=a+a+(b+b) by ac_rfl,← two_nsmul,← two_nsmul,ec,ed]
    ac_rfl
  rw [two_three (shadow z w).triple y eq]
  exact y

end

section

def ExceptTwo (h : Nat) := 0 < h ∧ h ≠ 2

def Possible (H : Type u) [AddCommGroup H] (X : Nat → Prop) :=
  ProductIntersections.InFamily (additive (K × H)) (fun y => y ∈ Core H) X

theorem integers_regular : Regular (K × Int) := by
  intro n f
  by_cases p : n = 0
  · subst n
    exact fun x => zero_nsmul x
  · let g := fun k : Int => n • ((0,k) : K × Int)
    have j : Function.Injective g := by
      intro a b t
      have r : n • a = n • b := congrArg Prod.snd t
      rw [nsmul_eq_mul,nsmul_eq_mul] at r
      exact (Int.mul_eq_mul_left_iff (by omega : (n:Int) ≠ 0)).mp r
    apply False.elim
    apply Set.infinite_range_of_injective j
    apply f.subset
    rintro _ ⟨k,rfl⟩
    exact ⟨(0,k),rfl⟩

theorem possible_integers : Possible Int ExceptTwo := by
  have e : Isolated {0} 2 2 (Core Int) (target Int) := by
    refine ⟨Set.finite_range _,core_zero _,fun _ _ _ z _ => z,?_,absorbs _,pair _⟩
    intro z r
    change z=0 at r
    rw [r,sub_zero]
    exact gap _
  let T := Extra (Core Int) 2 (target Int)
  have first : T 1 = Core Int := extra_one _ _ (by omega)
  have g : Displays T ExceptTwo := by
    intro h pos
    constructor
    · intro u z p
      rw [first]
      exact p.resolve_right (fun d => u.2 d.1)
    · intro v
      refine ⟨pos,?_⟩
      intro h2
      subst h
      have t := v (target Int) (.inr ⟨rfl,rfl⟩)
      rw [first] at t
      exact gap _ t
  obtain ⟨A,s⟩ := (e.table (by omega)).realize integers_regular g
  change Chain (T 1) ExceptTwo A at s
  rw [first] at s
  exact s.original (fun y => Nat.lt_irrefl 0 y.1)

abbrev Binary := Nat → ZMod 2

theorem binary_modulus : Modulus (K × Binary) 2 := by
  have killed : ∀ x : ZMod 2, x+x=0 := by decide +kernel
  have f : (multiples (K × Binary) 2).Finite := by
    apply (Set.finite_range (fun a : K => (a,(0:Binary)))).subset
    rintro _ ⟨x,rfl⟩
    refine ⟨x.1+x.1,?_⟩
    change (x.1+x.1,(0:Binary)) = (2:Nat) • x
    rw [two_nsmul]
    exact Prod.ext rfl (funext fun i => (killed (x.2 i)).symm)
  obtain ⟨e,m⟩ := modulus_exists (K × Binary)
  rcases (Nat.dvd_prime Nat.prime_two).mp (m.divides 2 f) with eq | eq
  · subst e
    apply False.elim
    apply Set.infinite_univ (α:=K × Binary)
    exact m.finite.subset (fun x _ => ⟨x,one_nsmul _⟩)
  · exact eq ▸ m

/-- The two embeddings use exactly the same ten letters in the same finite
direct factor K. Even the implication 3 → 2 changes with the ambient group. -/
theorem ambient_dependence :
    Possible Int ExceptTwo ∧ (∀ X, Possible Binary X → X 3 → X 2) ∧
      ¬ Possible Binary ExceptTwo := by
  have force : ∀ X, Possible Binary X → X 3 → X 2 :=
    fun _ a => forces_two binary_modulus a
  exact ⟨possible_integers,force,fun a =>
    (force _ a ⟨by omega,by omega⟩).2 rfl⟩

end

section

/-- Both direct factors are finite. Only the final binary factor is infinite. -/
abbrev Wide := Fin 5 → ZMod 16
abbrev Ambient := K × Wide × Binary

def double8 (x : ZMod 8) : ZMod 16 := ↑(x.val+x.val)

theorem double8_add : ∀ x y, double8 (x+y) = double8 x + double8 y := by decide +kernel

theorem double8_inj : ∀ x y, double8 x = double8 y → x=y := by decide +kernel

def direct : K →+ Ambient where
  toFun x := (x,0)
  map_zero' := rfl
  map_add' := by intro a b; simp

def inside : K →+ Ambient where
  toFun x := (0,(fun i => double8 (x i)),0)
  map_zero' := by
    apply Prod.ext rfl
    apply Prod.ext _ rfl
    exact funext fun i => (show double8 0=0 by decide +kernel)
  map_add' := by
    intro x y
    apply Prod.ext
    · exact (zero_add _).symm
    · apply Prod.ext
      · exact funext fun i => double8_add (x i) (y i)
      · exact (zero_add _).symm

theorem inside_inj : Function.Injective inside := by
  intro x y t
  funext i
  exact double8_inj _ _ (congrArg (fun z => z.2.1 i) t)

theorem even_target : inside ones ∈ multiples Ambient 2 := by
  refine ⟨(0,(fun _ => 1),0),?_⟩
  change (2:Nat) • ((0,(fun _ => 1),0) : Ambient) = inside ones
  rw [two_nsmul]
  apply Prod.ext
  · exact zero_add _
  · apply Prod.ext
    · exact funext fun _ => (show (1:ZMod 16)+1=double8 1 by decide +kernel)
    · exact zero_add _

theorem ambient_modulus : Modulus Ambient 2 := by
  have killed : ∀ x : ZMod 2, x+x=0 := by decide +kernel
  have f : (multiples Ambient 2).Finite := by
    apply (Set.finite_range (fun a : K × Wide => (a.1,a.2,(0:Binary)))).subset
    rintro _ ⟨x,rfl⟩
    refine ⟨(x.1+x.1,x.2.1+x.2.1),?_⟩
    change (x.1+x.1,x.2.1+x.2.1,(0:Binary)) = (2:Nat) • x
    rw [two_nsmul]
    exact Prod.ext rfl (Prod.ext rfl (funext fun i => (killed (x.2.2 i)).symm))
  obtain ⟨e,m⟩ := modulus_exists Ambient
  rcases (Nat.dvd_prime Nat.prime_two).mp (m.divides 2 f) with eq | eq
  · subst e
    apply False.elim
    apply Set.infinite_univ (α:=Ambient)
    exact m.finite.subset (fun x _ => ⟨x,one_nsmul _⟩)
  · exact eq ▸ m

def points (f : K →+ Ambient) : Set Ambient := Set.range (fun i => f (vec i))

theorem isolated_map {f : K →+ Ambient} (inj : Function.Injective f) :
    Isolated {0} 2 2 (points f) (f ones) := by
  have unit : ∀ n, f (vec n) ∈ Sums (points f) 1 := fun n => sum_one.mpr ⟨n,rfl⟩
  refine ⟨Set.finite_range _,⟨0,?_⟩,fun _ _ _ h _ => h,?_,?_,?_⟩
  · exact (congrArg f (show vec 0=0 from funext vector_zero)).trans f.map_zero
  · intro x p
    change x=0 at p
    rw [p,sub_zero]
    intro s
    obtain ⟨_,⟨i,rfl⟩,z,q,t⟩ := sum_succ.mp s
    obtain ⟨j,rfl⟩ := sum_one.mp q
    change f (vec i)+f (vec j)=f ones at t
    rw [← f.map_add] at t
    obtain ⟨k,b⟩ := vector_gap i j
    exact b (congrFun (inj t) k)
  · rintro _ ⟨n,rfl⟩
    have r : ones + vec n = vec (triple n).1 + vec (triple n).2.1 + vec (triple n).2.2 :=
      funext (vector_absorbs n)
    change f ones+f (vec n) ∈ Sums (points f) 3
    rw [← f.map_add,r,f.map_add,f.map_add]
    exact sum_add (sum_add (unit _) (unit _)) (unit _)
  · have r : ones+ones = vec 2+vec 0+(vec 9+vec 7) := funext vector_pair
    rw [← f.map_add,r,f.map_add,f.map_add,f.map_add]
    exact sum_add (sum_add (unit _) (unit _)) (sum_add (unit _) (unit _))

def OnPoints (f : K →+ Ambient) (X : Nat → Prop) :=
  ProductIntersections.InFamily (additive Ambient) (fun z => z ∈ points f) X

theorem inside_possible : OnPoints inside ExceptTwo := by
  have iso := isolated_map inside_inj
  let T := Extra (points inside) 2 (inside ones)
  have t : Table T := iso.table (by omega)
  have first : T 1 = points inside := extra_one _ _ (by omega)
  have ok : ∀ h, 0 < h → Verified T 2 ExceptTwo h := by
    intro h p
    constructor
    · intro good x a
      rw [first]
      exact a.resolve_right (fun y => good.2 y.1)
    · intro bad
      have h2 : h=2 := Classical.byContradiction fun e => bad ⟨p,e⟩
      subst h
      have v : inside ones ∈ T 2 := .inr ⟨rfl,rfl⟩
      refine ⟨inside ones,v,?_,sum_repeat 2 ⟨v,even_target⟩⟩
      rw [first]
      have a := iso.gap 0 rfl
      rwa [sub_zero] at a
  obtain ⟨A,s⟩ := realize_verified ambient_modulus t ⟨by omega,by omega⟩ ok
  rw [first] at s
  exact s.original (fun y => Nat.lt_irrefl 0 y.1)

/-- Even fixing the infinite group, two isomorphic embedded copies of the
same finite configuration need not have equal families of spectra. -/
theorem same_group :
    Function.Injective vec ∧ Function.Injective direct ∧ Function.Injective inside ∧
    (∀ X, OnPoints direct X → X 3 → X 2) ∧ OnPoints inside ExceptTwo ∧
      ¬ OnPoints direct ExceptTwo := by
  have force : ∀ X, OnPoints direct X → X 3 → X 2 :=
    fun _ a => forces_two ambient_modulus a
  refine ⟨?_,fun _ _ e => congrArg Prod.fst e,inside_inj,force,inside_possible,
    fun a => (force _ a ⟨by omega,by omega⟩).2 rfl⟩
  intro n m e
  apply Classical.byContradiction
  intro u
  obtain ⟨i,r⟩ := distinct n m u
  exact r (congrFun e i)

end

#print axioms same_group
#print axioms ambient_dependence
#print axioms forces_two
#print axioms vector_gap
#print axioms inside_possible

end AbelianSpectra.Example
