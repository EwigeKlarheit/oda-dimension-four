import M108

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

theorem first_cross {n:ℕ} (f:ℕ→L4) (h₀:U (f 0)≤r) (h₁:r<U (f n)):
    ∃a:ℕ,a<n ∧ U (f a)≤r ∧ r<U (f (a+1)):=by
  induction n with
  | zero=>exact (h₀.not_gt h₁).elim
  | succ n ih=>
    by_cases h:U (f n)≤r
    · exact ⟨n,Nat.lt_succ_self _,h,h₁⟩
    obtain ⟨a,ha,hb,hc⟩:=ih (lt_of_not_ge h)
    exact ⟨a,by omega,hb,hc⟩

omit [Fintype I] in
theorem segment_cross (hx:Summit (S.plank i j t 0) Q x) (hy:Summit (S.plank i j t 0) Q y)
    (h₀:U x≤r) (h₁:r<U y) (he:y=x+m • d) (hd:S.Walk i j d) (hq:Q d=0) (hm:0≤m):
    ∃p,Summit (S.plank i j t 0) Q p ∧ Summit (S.plank i j t 0) Q (p+d) ∧
      U p≤r ∧ r<U (p+d):=by
  let f:=fun n:ℕ=>x+(n:ℤ) • d
  have hf₀:f 0=x:=by simp[f]
  have hf₁:f m.toNat=y:=by unfold f;rw [Int.toNat_of_nonneg hm,he]
  obtain ⟨a,ha,hb,hc⟩:=first_cross (U:=U) (r:=r) (n:=m.toNat) f (by rwa[hf₀]) (by rwa[hf₁])
  have hs(n:ℕ) (hn:n≤m.toNat):Summit (S.plank i j t 0) Q (f n):=
    Crest.segment hx hy he hd hq (by omega) (by omega)
  have he₁:f a+d=f (a+1):=by unfold f;rw[Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]
  refine ⟨f a,hs a ha.le,?_,hb,?_⟩
  · rw [he₁];exact hs _ ha
  rwa[he₁]

end Oda.Concrete.Smooth

