import M25

set_option autoImplicit false
namespace Oda.Concrete.White
variable {d m n : ℤ} {A B C : ℤ → ℤ}

namespace Wheel
variable (a:Wheel d A)
include a

theorem zero (m:ℤ) : A m=0 ↔ m%d=0 := by
  have h:A 0=0:=by rw[a.eq];simp
  simpa [h] using a.same (m:=m) (n:=0)

theorem first : 0<A 1:=by
  have := a.lo 1
  have : A 1≠0:=fun e=>by have := a.unit _ e;rw[Int.emod_eq_of_lt (by omega) a.pos] at this;omega
  omega

theorem neg (hn:m%d≠0) : A (-m)=d-A m:=by
  have h:A (m + -m)=0:=by rw[add_neg_cancel,a.eq];simp
  have := a.lo m; have := a.lo (-m); have := mt (a.unit m) hn
  rcases a.add m (-m) with h'|h'<;>omega

theorem surj {j:ℤ} (hj:0≤j) (hj':j<d) : ∃m,A m=j:=by
  let f : (Finset.Ico 0 d : Finset ℤ) → (Finset.Ico 0 d : Finset ℤ) :=
    fun m=> ⟨A m,Finset.mem_Ico.mpr ⟨a.lo m,a.hi m⟩⟩
  have hi : Function.Injective f:=by
    intro x y h
    obtain ⟨x₁,x₂⟩:=Finset.mem_Ico.mp x.2
    obtain ⟨y₁,y₂⟩:=Finset.mem_Ico.mp y.2
    apply Subtype.ext
    have e : A x=A y:=congrArg Subtype.val h
    simpa [Int.emod_eq_of_lt x₁ x₂, Int.emod_eq_of_lt y₁ y₂] using a.same.mp e
  obtain ⟨m,hm⟩:=Finite.surjective_of_injective hi ⟨j,Finset.mem_Ico.mpr ⟨hj,hj'⟩⟩
  exact ⟨m,congrArg Subtype.val hm⟩

end Wheel

structure Cluster (d:ℤ) (A B C:ℤ→ℤ) : Prop where
  a:Wheel d A
  b:Wheel d B
  c:Wheel d C
  x:1<A 1
  y:1<B 1
  z:1<C 1
  law:∀m,m%d≠0→A m+B m+C m=d+m%d

end Oda.Concrete.White

