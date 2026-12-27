import CubeGeometry

/-!
# The only extra sums compatible with success by order T

Testing against the missing residue Z and against the missing bottom
row proves necessity. The reverse implication follows from explicit
one-step absorption of every listed extra sum.
-/
set_option autoImplicit false
namespace AbelianSpectra.Cube
open Scalar Nathanson
variable {d h l : Nat} {x y k : Int}

/-- An extra common h-sum x cannot spoil success at order l. -/
def Hidden (d h l : Nat) (x : Int) :=
  ∀ y∈Sums (core d) (l-h), x+y∈Sums (core d) l

def Layer (d h : Nat) (u x : Int) :=
  ∃ k : Int, 0 ≤ k ∧ k < (h:Int) ∧ x=u+k*N d

def Profile (d h : Nat) (x : Int) :=
  x∈Sums (core d) h ∨ h=d ∧ Layer d d (U d) x ∨
    h=d+1 ∧ Layer d (d+1) (V d) x

theorem Hidden.bounds (a : Hidden d h l x) (p : h ≤ l) : 0 ≤ x ∧ x ≤ (h:Int)*D d := by
  have b := (Cube.bounds (a _ (zero_mem _ _))).1
  have c := (Cube.bounds (a _ (max_mem _ _))).2
  rw [Int.ofNat_sub p,sub_mul] at c
  omega

theorem Hidden.reflected (a : Hidden d h l x) (p : h ≤ l) :
    Hidden d h l ((h:Int)*D d-x) := by
  intro y t
  have b := reflect (a _ (reflect t))
  rw [Int.ofNat_sub p,sub_mul,
    show (l:Int)*D d-(x+((l:Int)*D d-(h:Int)*D d-y))=(h:Int)*D d-x+y by omega] at b
  exact b

theorem Hidden.later {m : Nat} (a : Hidden d h l x) (b : h ≤ l) (c : l ≤ m) :
    Hidden d h m x := by
  intro y t
  rw [show m-h=l-h+(m-l) by omega] at t
  obtain ⟨i,s,j,u,rfl⟩ := sum_parts t
  have z := sum_add (a _ s) u
  rw [show l+(m-l)=m by omega,add_assoc] at z
  exact z

theorem aboveU (d : Nat) : (d:Int)*(M d+1) < U d := by
  unfold U M
  have : 0 ≤ (d:Int) := by omega
  linarith

theorem aboveV (d : Nat) : ((d:Int)+1)*(M d+1) < V d := by
  unfold V N
  linarith

theorem belowU (d : Nat) : U d < N d := by unfold U N; omega

theorem belowV (d : Nat) : V d < N d := by unfold V; omega

theorem Hidden.layer {u : Int} (a : Hidden d h l x) (p : h ≤ l)
    (b : (h:Int)*(M d+1) < u) (f : 0 ≤ k) (e : x=u+k*N d) : Layer d h u x := by
  refine ⟨k,f,?_,e⟩
  have c := (a.bounds p).2
  unfold D at c
  rw [mul_add] at c
  by_contra w
  have := mul_le_mul_of_nonneg_right (show (h:Int) ≤ k by omega)
    (show 0 ≤ N d by have := n_pos d; omega)
  omega

theorem small_digit {j : Int} (q : ((d:Int)+1)*M d+j < N d) : j ≤ (d:Int)+2 := by
  unfold N at q
  omega

theorem Hidden.digits (g : Hidden d h (T d) x) (p : h ≤ T d)
    {i j k : Int} (ai : 0 ≤ i) (bi : i ≤ (d:Int)+1)
    (aj : 0 ≤ j) (bj : j ≤ M d-1) (ak : 0 ≤ k) (bk : k ≤ (h:Int))
    (q : i*M d+j < N d) (e : i*M d+j+k*N d=x) : Profile d h x := by
  have t := t_cast d
  have m : M d=2*(d:Int)+3 := rfl
  have block (α β : Int) (a₁ : 0 ≤ α) (b₁ : α ≤ ((T d-h:Nat):Int))
      (a₂ : 0 ≤ β) (b₂ : β ≤ ((T d-h:Nat):Int))
      (r : (i+α)*M d+(j+β)=Z d ∨ (i+α)*M d+(j+β)=Z d+N d) : False := by
    have z := g (α*M d+β) (box.mpr ⟨α,β,0,a₁,b₁,a₂,b₂,by omega,by omega,by ring⟩)
    rcases r with r|r
    · apply forbidden d k
      rw [←r,show (i+α)*M d+(j+β)+k*N d=x+(α*M d+β) by rw [←e]; ring]
      exact z
    apply forbidden d (k+1)
    rw [show Z d+(k+1)*N d=(Z d+N d)+k*N d by ring,←r,
      show (i+α)*M d+(j+β)+k*N d=x+(α*M d+β) by rw [←e]; ring]
    exact z
  have block₂ (l : (h:Int) < i) (b : j ≤ (d:Int)+2)
      (z : h < d ∨ 0 < j) : False := by
    apply block (2*(d:Int)+2-i) ((d:Int)+2-j) (by omega) (by omega) (by omega) (by omega)
    right
    rw [z_shift]
    ring
  by_cases s : i=(d:Int)+1
  · rw [s] at q e
    have f := small_digit q
    by_cases w : h ≤ d
    · by_cases u : h=d ∧ j=0
      · obtain ⟨rfl,rfl⟩ := u
        rw [add_zero] at e
        exact .inr (.inl ⟨rfl,g.layer p (aboveU _) ak e.symm⟩)
      exact (block₂ (by omega) f (by omega)).elim
    by_cases v : j ≤ (h:Int)
    · exact .inl (box.mpr ⟨(d:Int)+1,j,k,by omega,by omega,aj,v,ak,bk,e⟩)
    have r : h=d+1 := by omega
    subst h
    refine .inr (.inr ⟨rfl,g.layer p (by rw [Int.natCast_succ]; exact aboveV d) ak ?_⟩)
    unfold V N
    unfold N at e
    omega
  have i₀ : i ≤ (d:Int) := by omega
  by_cases u : j ≤ (h:Int)
  · by_cases v : i ≤ (h:Int)
    · exact .inl (box.mpr ⟨i,j,k,ai,v,aj,u,ak,bk,e⟩)
    exact (block₂ (by omega) (by omega) (by omega)).elim
  by_cases r : (h:Int) ≤ i+(d:Int)+1
  · exfalso
    apply block ((d:Int)-i) (M d-1-j) (by omega) (by omega) (by omega) (by omega)
    left
    rw [z_eq]
    ring
  by_cases w : k=0
  · have z := g (M d-1-j) (box.mpr
      ⟨0,M d-1-j,0,by omega,by omega,by omega,by omega,by omega,by omega,by ring⟩)
    rw [w,zero_mul] at e
    rw [show x+(M d-1-j)=i*M d+(M d-1) by omega] at z
    exact (bottom i₀ z).elim
  left
  refine box.mpr ⟨i+(d:Int)+2,j-(d:Int),k-1,by omega,by omega,by omega,by omega,
    by omega,by omega,?_⟩
  rw [←e]
  unfold N M
  ring

theorem Hidden.low (g : Hidden d h (T d) x) (p : h ≤ T d)
    (b : x < ((h:Int)+1)*N d) : Profile d h x := by
  have a := (g.bounds p).1
  obtain ⟨k,ak,bk,r,s⟩ := cover (l := N d-1) (r := N d) (h := h) (by omega) a
    (by rw [add_mul,one_mul] at b; omega)
  have m : (d:Int)+3 ≤ M d := by unfold M; omega
  have ext : N d ≤ ((d:Int)+1)*M d+M d := by unfold N; omega
  obtain ⟨i,ai,bi,u,v⟩ := cover (l := M d-1) (r := M d) (h := d+1) (by omega) r
    (by rw [Int.natCast_succ]; omega)
  rw [Int.natCast_succ] at bi
  exact g.digits p ai bi u v ak bk (by omega) (by omega)

theorem Hidden.profile (g : Hidden d h (T d) x) (p : h ≤ T d) : Profile d h x := by
  by_cases f : x < ((h:Int)+1)*N d
  · exact g.low p f
  have b := (g.bounds p).2
  unfold D at b
  rw [mul_add] at b
  rw [add_mul,one_mul] at f
  have m : 0 ≤ M d+1 := by have := m_pos d; omega
  have large : d+1 < h := by
    by_contra z
    have c := mul_le_mul_of_nonneg_right (show (h:Int) ≤ (d:Int)+1 by omega) m
    have t := aboveV d
    unfold V at t
    omega
  have t := short₂ d
  have c := mul_le_mul_of_nonneg_right (show (h:Int) ≤ (T d:Int) by omega) m
  have n := mul_nonneg (show 0 ≤ (h:Int) by omega) (show 0 ≤ N d by have := n_pos d; omega)
  have r := (g.reflected p).low p (by unfold D; rw [mul_add,add_mul,one_mul]; omega)
  rcases r with r|⟨a,_⟩|⟨a,_⟩
  · left
    simpa only [sub_sub_cancel] using reflect r
  · omega
  · omega


theorem Layer.gap {u : Int} (a : Layer d h u x)
    (b : (h:Int)*(M d+1) < u) (c : u < N d) : x∉Sums (core d) h := by
  obtain ⟨k,_,_,rfl⟩ := a
  intro z
  obtain ⟨i,j,l,ai,bi,aj,bj,_,_,e⟩ := box.mp z
  have m : 0 ≤ M d := by have := m_pos d; omega
  have n : 0 ≤ N d := by have := n_pos d; omega
  by_cases g : l ≤ k
  · have p := mul_le_mul_of_nonneg_right g n
    have q := mul_le_mul_of_nonneg_right bi m
    rw [mul_add,mul_one] at b
    omega
  have p := mul_le_mul_of_nonneg_right (show k+1 ≤ l by omega) n
  rw [add_mul,one_mul] at p
  have q := mul_nonneg ai m
  omega

theorem goodU (a : Layer d d (U d) x) : Single.Good (core d) d x := by
  refine ⟨⟨a.gap (aboveU d) (belowU d),?_⟩,?_⟩
  · obtain ⟨k,ak,bk,rfl⟩ := a
    rintro _ ⟨i,j,l,ai,bi,aj,bj,al,bl,rfl⟩
    by_cases g : i=0
    · subst i
      refine box.mpr ⟨(d:Int)+1,j,l+k,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
      unfold U
      ring
    rw [show i=1 by omega]
    refine box.mpr ⟨0,j+(d:Int),l+k+1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    unfold U N M
    ring
  obtain ⟨k,ak,bk,rfl⟩ := a
  refine box.mpr ⟨d,d,2*k+1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  unfold U N M
  ring

theorem goodV (a : Layer d (d+1) (V d) x) : Single.Good (core d) (d+1) x := by
  refine ⟨⟨a.gap (by rw [Int.natCast_succ]; exact aboveV d) (belowV d),?_⟩,?_⟩
  · obtain ⟨k,ak,bk,rfl⟩ := a
    rintro _ ⟨i,j,l,ai,bi,aj,bj,al,bl,rfl⟩
    by_cases g : j=0
    · subst j
      refine box.mpr ⟨(d:Int)+1+i,(d:Int)+2,l+k,by omega,by omega,by omega,by omega,
        by omega,by omega,?_⟩
      unfold V N
      ring
    rw [show j=1 by omega]
    refine box.mpr ⟨i,0,l+k+1,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
    unfold V
    ring
  obtain ⟨k,ak,bk,rfl⟩ := a
  refine box.mpr ⟨(d:Int)+1,(d:Int)+1,2*k+1,
    by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  unfold V N
  ring

theorem extend (u : Single.Hole (core d) h x) (g : h < l) : Hidden d h l x := by
  intro y v
  have a := u.extend v
  rw [show h+(l-h)=l by omega] at a
  exact a.resolve_right fun r => by have := r.1; omega

/-- The condition does not depend on which later order up to T succeeds. -/
theorem hidden_iff (a : h < l) (b : l ≤ T d) : Hidden d h l x ↔ Profile d h x := by
  refine ⟨fun g => (g.later a.le b).profile (by omega),?_⟩
  rintro (z|⟨rfl,t⟩|⟨rfl,t⟩)
  · intro y v
    have r := sum_add z v
    rwa [show h+(l-h)=l by omega] at r
  · exact extend (goodU t).toHole a
  · exact extend (goodV t).toHole a

/-- Every possible pair of extra sums obstructs success at order T. -/
theorem clash (a : Layer d d (U d) x) (b : Layer d (d+1) (V d) y) :
    x+y∉Sums (core d) (T d) := by
  obtain ⟨i,_,_,rfl⟩ := a
  obtain ⟨j,_,_,rfl⟩ := b
  rw [show U d+i*N d+(V d+j*N d)=Z d+(i+j+1)*N d by unfold V Z; ring]
  exact forbidden d _

#print axioms hidden_iff
#print axioms clash

end AbelianSpectra.Cube
