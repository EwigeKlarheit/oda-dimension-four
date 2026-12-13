import M126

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

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}


theorem Orders.fixed (O:Orders A U r F)
    (hf:U f*F f≤0) (hx:x∈A) (hy:y∈A) (he:y=x+n • f):
    U x≤r ↔ U y≤r:=by
  by_contra hn;exact hf.not_gt (Toggles.scale hn O hx hy he)

theorem Orders.narrow {C:Set L4} (O:Orders A U r F) (he:C⊆A):Orders C U r F:=
  fun x hx y hy=>O x ⟨he hx.1,hx.2⟩ y ⟨he hy.1,hy.2⟩

theorem Toggles.slide (H:Toggles U r x (x+e)) (O:Orders A U r F)
    (hf:U f*F f≤0) (hx:x∈A) (hy:x+e∈A) (ha:x+f∈A) (hb:x+e+f∈A):
    |U f| < |U e|:=
  H.spacing rfl (O.fixed hf hx ha (n:=1) (by simp)) (O.fixed hf hy hb (n:=1) (by simp))

theorem Toggles.split (H:Toggles U r x (x+n • f)) (hn:0≤n):
    ∃a:ℤ,0≤a ∧ a<n ∧ Toggles U r (x+a • f) (x+a • f+f):=by
  by_contra h
  have hk (m:ℕ) (hm:(m:ℤ)≤n):U x≤r ↔ U (x+(m:ℤ) • f)≤r:=by
    induction m with
    | zero=>simp
    | succ m ih=>
      have he:¬Toggles U r (x+(m:ℤ) • f) (x+(m:ℤ) • f+f):=
        fun he=>h ⟨m,by omega,by omega,he⟩
      rw [Nat.cast_succ,add_smul,one_smul,←add_assoc]
      exact (ih (by omega)).trans (not_not.mp he)
  exact H (by simpa [Int.toNat_of_nonneg hn] using hk n.toNat (by omega))

end Oda.Concrete.Smooth

