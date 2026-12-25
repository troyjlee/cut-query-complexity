import CutQueryComplexity.Quantum.GraphLearning.CountingLower
import CutQueryComplexity.Quantum.GraphLearning.SparseCost
import CutQueryComplexity.DeterministicSparsifier.SpectralFacts
import Mathlib.Data.Fintype.Perm

/-! # Labelled bipartite hard families with isolated padding

Padding does not increase the number of effective queried addresses or
answer symbols. All statements use arbitrary finite workspace.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open QuantumQueryComplexity Finset
open scoped Classical

section Padding
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

def padWeight (f : V ↪ Fin n) (G : CapacityGraph V 1) (u v : Fin n) : Fin 2 :=
  if hu : u ∈ Set.range f then
    if hv : v ∈ Set.range f then G.w (Classical.choose hu) (Classical.choose hv)
    else 0
  else 0

def padCapacity (f : V ↪ Fin n) (G : CapacityGraph V 1) : CapacityGraph (Fin n) 1 where
  w := padWeight f G
  symm u v := by
    unfold padWeight
    split_ifs <;> simp [G.symm]
  diag v := by unfold padWeight; split_ifs <;> simp [G.diag]

@[simp] theorem padCapacity_w (f : V ↪ Fin n) (G : CapacityGraph V 1) (a b : V) :
    (padCapacity f G).w (f a) (f b) = G.w a b := by
  change padWeight f G (f a) (f b) = G.w a b
  unfold padWeight
  rw [dite_eq_left ⟨a,rfl⟩, dite_eq_left ⟨b,rfl⟩]
  congr 1
  · exact f.injective (Classical.choose_spec (show f a ∈ Set.range f from ⟨a,rfl⟩))
  · exact f.injective (Classical.choose_spec (show f b ∈ Set.range f from ⟨b,rfl⟩))

theorem padCapacity_zero (f : V ↪ Fin n) (G : CapacityGraph V 1) {u v : Fin n}
    (h : u ∉ Set.range f ∨ v ∉ Set.range f) : (padCapacity f G).w u v = 0 := by
  unfold padCapacity padWeight
  rcases h with h | h <;> simp [h]

theorem padCapacity_injective (f : V ↪ Fin n) : Function.Injective (padCapacity f) := by
  intro G H h
  apply CapacityGraph.ext
  funext a b
  simpa using congrArg (fun K : CapacityGraph (Fin n) 1 => K.w (f a) (f b)) h

theorem padCapacity_toWeighted (f : V ↪ Fin n) (G : CapacityGraph V 1) :
    (padCapacity f G).toWeighted = DeterministicSparsifier.pushGraph f G.toWeighted := by
  apply WeightedGraph.ext
  funext u v
  by_cases hu : u ∈ Set.range f
  · by_cases hv : v ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hu
      obtain ⟨b,rfl⟩ := hv
      rw [DeterministicSparsifier.pushGraph_w_apply]
      simp [CapacityGraph.toWeighted]
    · rw [DeterministicSparsifier.pushGraph_w_eq_zero _ _ (Or.inr hv)]
      simp [CapacityGraph.toWeighted, padCapacity_zero f G (Or.inr hv)]
  · rw [DeterministicSparsifier.pushGraph_w_eq_zero _ _ (Or.inl hu)]
    simp [CapacityGraph.toWeighted, padCapacity_zero f G (Or.inl hu)]

theorem padCapacity_cut (f : V ↪ Fin n) (G : CapacityGraph V 1) (T : Finset (Fin n)) :
    (padCapacity f G).cut T = G.cut (univ.filter fun a => f a ∈ T) := by
  have h := DeterministicSparsifier.cut_pushGraph f G.toWeighted T
  rw [← padCapacity_toWeighted, CapacityGraph.toWeighted_cut, CapacityGraph.toWeighted_cut] at h
  exact_mod_cast h

def smallerSupport (G : CapacityGraph V 1) (v : V) : Finset V :=
  univ.filter fun u => G.w v u ≠ 0

theorem padSupport (f : V ↪ Fin n) (G : CapacityGraph V 1) (a : V) :
    rowSupport (padCapacity f G) (f a) = (smallerSupport G a).map f := by
  ext u
  by_cases hu : u ∈ Set.range f
  · obtain ⟨b,rfl⟩ := hu
    simp [smallerSupport]
  · have hnot : u ∉ (smallerSupport G a).map f := by
      intro h
      obtain ⟨b,_,rfl⟩ := mem_map.mp h
      exact hu ⟨b,rfl⟩
    simp [hnot, padCapacity_zero f G (Or.inr hu)]

theorem padSupport_zero (f : V ↪ Fin n) (G : CapacityGraph V 1) {u : Fin n}
    (hu : u ∉ Set.range f) : rowSupport (padCapacity f G) u = ∅ := by
  ext v
  simp [padCapacity_zero f G (Or.inl hu)]

theorem pad_degreeBound (f : V ↪ Fin n) (G : CapacityGraph V 1) (d : ℕ)
    (h : ∀ a, (smallerSupport G a).card ≤ d) :
    DegreeBound (padCapacity f G) d := by
  intro u
  by_cases hu : u ∈ Set.range f
  · obtain ⟨a,rfl⟩ := hu
    simpa [padSupport] using h a
  · simp [padSupport_zero f G hu]

theorem pad_degreeMass_le (f : V ↪ Fin n) (G : CapacityGraph V 1) (d : ℕ)
    (h : ∀ a, (smallerSupport G a).card ≤ d) :
    degreeMass (padCapacity f G) ≤ Fintype.card V * d := by
  unfold degreeMass
  rw [← sum_subset (show (univ.map f : Finset (Fin n)) ⊆ univ from subset_univ _)
    (fun u _ hu => ?_), sum_map]
  · calc
      _ ≤ ∑ _a : V, d := by apply sum_le_sum; intro a _; simpa [padSupport] using h a
      _ = _ := by simp
  · rw [padSupport_zero f G (by rintro ⟨a,rfl⟩; exact hu (mem_map.mpr ⟨a,mem_univ _,rfl⟩))]
    simp

def embedVertices (V : Type) [Fintype V] {n : ℕ} (h : Fintype.card V ≤ n) : V ↪ Fin n :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb h)

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- Effective-address counting bound for any injective finite hard family,
irrespective of the number of isolated padding vertices. -/
theorem padded_family_count (Alg : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (f : V ↪ Fin n) (g : X → CapacityGraph V 1) (hg : Function.Injective g)
    (q : ℕ) (hs : ∀ x, (2/3 : ℝ) ≤ Alg.prob (capacityRead (padCapacity f (g x))) q
      (padCapacity f (g x))) :
    Fintype.card X ≤ (1 + 2^(Fintype.card V) * ((Fintype.card V)^2+1))^(2*q) := by
  let b := Fintype.card V
  have hb : b ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  let sel := fun (T : Finset (Fin n)) => (univ.filter fun a => f a ∈ T : Finset V)
  let read := fun (x : X) (T : Finset V) => (g x).read T
  let enc : Fin (1 * b * b + 1) → CutAnswer n 1 :=
    Fin.castLE (by simp only [one_mul]; nlinarith [Nat.mul_le_mul hb hb])
  have he (x : X) : enc ∘ read x ∘ sel = capacityRead (padCapacity f (g x)) := by
    funext T
    apply Fin.ext
    exact (padCapacity_cut f (g x) T).symm
  have h := reconstruction_counting_lower Alg sel enc read (padCapacity f ∘ g)
    ((padCapacity_injective f).comp hg) q (fun x => by rw [he]; exact hs x)
  simpa [Fintype.card_finset, pow_two, b] using h

end Padding

section Bipartite
variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

def bipartiteGraph (M : P → Q → Fin 2) : CapacityGraph (P ⊕ Q) 1 where
  w u v := match u,v with
    | .inl a, .inr b => M a b
    | .inr b, .inl a => M a b
    | _, _ => 0
  symm u v := by cases u <;> cases v <;> rfl
  diag u := by cases u <;> rfl

theorem bipartiteGraph_injective : Function.Injective (bipartiteGraph (P:=P) (Q:=Q)) := by
  intro M N h
  funext a b
  exact congrArg (fun G : CapacityGraph (P ⊕ Q) 1 => G.w (.inl a) (.inr b)) h

theorem bipartite_left_support (M : P → Q → Fin 2) (a : P) :
    smallerSupport (bipartiteGraph M) (.inl a) =
      (univ.filter fun b => M a b ≠ 0).map Function.Embedding.inr := by
  ext (b|b) <;> rw [smallerSupport, mem_filter] <;> simp [bipartiteGraph]

theorem bipartite_right_support (M : P → Q → Fin 2) (b : Q) :
    smallerSupport (bipartiteGraph M) (.inr b) =
      (univ.filter fun a => M a b ≠ 0).map Function.Embedding.inl := by
  ext (a|a) <;> rw [smallerSupport, mem_filter] <;> simp [bipartiteGraph]

theorem bipartite_degree_cap (k : ℕ) (M : Fin k → Fin k → Fin 2)
    (u : Fin k ⊕ Fin k) : (smallerSupport (bipartiteGraph M) u).card ≤ k := by
  cases u with
  | inl a => rw [bipartite_left_support, card_map]; exact card_finset_fin_le _
  | inr b => rw [bipartite_right_support, card_map]; exact card_finset_fin_le _

end Bipartite

private theorem effective_base_le (b : ℕ) :
    1 + 2^b * (b^2+1) ≤ 2^(3*b+2) := by
  have h : b+1 ≤ 2^b := by
    induction b with
    | zero => decide
    | succ b ih => rw [pow_succ]; omega
  have hsq : b^2 ≤ 2^(2*b) := by
    have h' := Nat.pow_le_pow_left (show b ≤ 2^b by omega) 2
    simpa [← pow_mul, Nat.mul_comm] using h'
  have hp : 1 ≤ 2^(2*b) := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hb : b^2+1 ≤ 2^(2*b+1) := by rw [show 2^(2*b+1) = 2^(2*b)*2 from pow_succ _ _]; omega
  have hc := Nat.mul_le_mul_left (2^b) hb
  rw [← pow_add] at hc
  have hpos : 1 ≤ 2^(b+(2*b+1)) := Nat.succ_le_of_lt (pow_pos (by decide) _)
  calc
    _ ≤ 2^(b+(2*b+1)) + 1 := by omega
    _ ≤ _ := by rw [show 3*b+2 = b+(2*b+1)+1 by omega,pow_succ]; omega


section Lower
variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Arbitrary k by k bipartite graphs supported on 2k vertices give a linear
lower bound in k, when k^2 edges and 2k vertices are allowed. -/
theorem sparse_learning_lower (Alg : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (k m q : ℕ) (hk : 0 < k) (hn : 2*k ≤ n) (hm : k*k ≤ m)
    (hs : ∀ G, degreeMass G ≤ 2*m →
      (2/3 : ℝ) ≤ Alg.prob (capacityRead G) q G) :
    k ≤ 16*q := by
  let V := Fin k ⊕ Fin k
  have hV : Fintype.card V = 2*k := by simp [V]; omega
  let f := embedVertices V (hV ▸ hn)
  have hcount := padded_family_count Alg f (bipartiteGraph (P:=Fin k) (Q:=Fin k))
    bipartiteGraph_injective q (fun M => hs _ (by
      have h := pad_degreeMass_le f (bipartiteGraph M) k (bipartite_degree_cap k M)
      rw [hV] at h
      exact h.trans (by nlinarith)))
  have hc : 2^(k*k) ≤ (1 + 2^(2*k) * ((2*k)^2+1))^(2*q) := by
    simpa [hV, Fintype.card_fun, ← pow_mul] using hcount
  have hpow := hc.trans (Nat.pow_le_pow_left (effective_base_le (2*k)) (2*q))
  rw [← pow_mul] at hpow
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have h' : k*k ≤ k*(16*q) := h.trans (by nlinarith)
  exact Nat.le_of_mul_le_mul_left h' hk

/-- The same family gives a linear lower bound for a degree cap. -/
theorem linear_degree_lower (Alg : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (k d q : ℕ) (hk : 0 < k) (hn : 2*k ≤ n) (hd : k ≤ d)
    (hs : ∀ G, DegreeBound G d → (2/3 : ℝ) ≤ Alg.prob (capacityRead G) q G) :
    k ≤ 16*q := by
  let V := Fin k ⊕ Fin k
  have hV : Fintype.card V = 2*k := by simp [V]; omega
  let f := embedVertices V (hV ▸ hn)
  have hcount := padded_family_count Alg f (bipartiteGraph (P:=Fin k) (Q:=Fin k))
    bipartiteGraph_injective q (fun M => hs _ (pad_degreeBound f _ d
      (fun v => (bipartite_degree_cap k M v).trans hd)))
  have hc : 2^(k*k) ≤ (1 + 2^(2*k) * ((2*k)^2+1))^(2*q) := by
    simpa [hV, Fintype.card_fun, ← pow_mul] using hcount
  have hpow := hc.trans (Nat.pow_le_pow_left (effective_base_le (2*k)) (2*q))
  rw [← pow_mul] at hpow
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have h' : k*k ≤ k*(16*q) := h.trans (by nlinarith)
  exact Nat.le_of_mul_le_mul_left h' hk

/-- Independent matchings between each pair of public blocks create d-regular
graphs and encode a table of d² permutations. -/
def permutationMatrix (d k : ℕ) (π : Fin d → Fin d → Equiv.Perm (Fin k))
    (a b : Fin d × Fin k) : Fin 2 := if π a.1 b.1 a.2 = b.2 then 1 else 0

theorem permutationMatrix_injective (d k : ℕ) :
    Function.Injective (permutationMatrix d k) := by
  intro π σ h
  funext i j
  apply Equiv.ext
  intro a
  have hh := congrArg (fun M => M (i,a) (j,π i j a)) h
  simp only [permutationMatrix, ite_true] at hh
  split_ifs at hh with he
  · exact he.symm
  · exact False.elim (by contradiction)

theorem permutation_degree_cap (d k : ℕ) (π : Fin d → Fin d → Equiv.Perm (Fin k))
    (u : (Fin d × Fin k) ⊕ (Fin d × Fin k)) :
    (smallerSupport (bipartiteGraph (permutationMatrix d k π)) u).card ≤ d := by
  cases u with
  | inl a =>
    rw [bipartite_left_support, card_map]
    have he : (univ.filter fun b => permutationMatrix d k π a b ≠ 0) =
        (univ : Finset (Fin d)).image (fun j => (j,π a.1 j a.2)) := by
      ext b
      rw [mem_filter, mem_image]
      constructor
      · intro h
        refine ⟨b.1,mem_univ _,Prod.ext rfl ?_⟩
        have hh := h.2
        unfold permutationMatrix at hh
        split_ifs at hh with he
        · exact he
        · contradiction
      · rintro ⟨j,_,rfl⟩
        simp [permutationMatrix]
    rw [he]
    exact card_image_le.trans (by simp)
  | inr b =>
    rw [bipartite_right_support, card_map]
    have he : (univ.filter fun a => permutationMatrix d k π a b ≠ 0) =
        (univ : Finset (Fin d)).image (fun i => (i,(π i b.1).symm b.2)) := by
      ext a
      rw [mem_filter, mem_image]
      constructor
      · intro h
        refine ⟨a.1,mem_univ _,Prod.ext rfl ?_⟩
        have hh := h.2
        unfold permutationMatrix at hh
        split_ifs at hh with he
        · exact (Equiv.symm_apply_eq _).mpr he.symm
        · contradiction
      · rintro ⟨i,_,rfl⟩
        simp [permutationMatrix]
    rw [he]
    exact card_image_le.trans (by simp)

/-- A degree-d learning algorithm must distinguish (k!)^(d²) graphs, using
2dk vertices and no graph-dependent oracle address reduction. -/
theorem degree_learning_count (Alg : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (d k q : ℕ) (hn : 2*d*k ≤ n)
    (hs : ∀ G, DegreeBound G d → (2/3 : ℝ) ≤ Alg.prob (capacityRead G) q G) :
    (k.factorial)^(d*d) ≤ (1 + 2^(2*d*k) * ((2*d*k)^2+1))^(2*q) := by
  let V := (Fin d × Fin k) ⊕ (Fin d × Fin k)
  have hV : Fintype.card V = 2*d*k := by simp [V]; ring
  let f := embedVertices V (hV ▸ hn)
  have hcount := padded_family_count Alg f (bipartiteGraph ∘ permutationMatrix d k)
    (bipartiteGraph_injective.comp (permutationMatrix_injective d k)) q
    (fun π => hs _ (pad_degreeBound f _ d (permutation_degree_cap d k π)))
  simpa [hV, Fintype.card_fun, Fintype.card_perm, ← pow_mul] using hcount

/-- The balanced dyadic specialization gives the d log(n/d) lower bound:
take k=2^(t+1) and 2dk ≤ n. -/
theorem degree_learning_lower_dyadic (Alg : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (d t q : ℕ) (hd : 0 < d) (hn : 2*d*2^(t+1) ≤ n)
    (hs : ∀ G, DegreeBound G d → (2/3 : ℝ) ≤ Alg.prob (capacityRead G) q G) :
    d*t ≤ 32*q := by
  let l := 2^t
  let k := 2^(t+1)
  have hl : 0 < l := by dsimp [l]; positivity
  have hk : k = 2*l := by dsimp [k,l]; rw [pow_succ, Nat.mul_comm]
  have hf : 2^(t*l) ≤ k.factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial (show l ≤ k by omega)
    rw [show k-l=l by omega] at h
    calc
      _ = l^l := by dsimp [l]; rw [pow_mul]
      _ ≤ l.factorial*l^l := by
        exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ (Nat.factorial_pos _))
      _ ≤ _ := h
  have hc := degree_learning_count Alg d k q hn hs
  have hpow := (Nat.pow_le_pow_left hf (d*d)).trans
    (hc.trans (Nat.pow_le_pow_left (effective_base_le (2*d*k)) (2*q)))
  rw [← pow_mul, ← pow_mul] at hpow
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have h' : (d*l)*(d*t) ≤ (d*l)*(32*q) := by
    have hh : 1 ≤ d*l := Nat.mul_pos hd hl
    have hbase : 3*(2*d*k)+2 ≤ 16*(d*l) := by
      rw [hk, show 3*(2*d*(2*l))+2 = 12*(d*l)+2 by ring]
      omega
    calc
      _ = t*l*(d*d) := by ring
      _ ≤ _ := h
      _ ≤ (16*(d*l))*(2*q) := Nat.mul_le_mul_right _ hbase
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h' (Nat.mul_pos hd hl)

/-- All parameters: for feasible edge caps, the native query lower bound is
Omega(sqrt m), even allowing bounded error. -/
theorem sparse_lower_all (Alg : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (m q : ℕ) (hn : 2 ≤ n) (hm : m ≤ n*n)
    (hs : ∀ G, degreeMass G ≤ 2*m → (2/3 : ℝ) ≤ Alg.prob (capacityRead G) q G) :
    Nat.sqrt m ≤ 48*q := by
  let k := min (n/2) (Nat.sqrt m)
  have hk1 : 2*k ≤ n := by
    have h := min_le_left (n/2) (Nat.sqrt m)
    omega
  have hk2 : k*k ≤ m :=
    (Nat.mul_le_mul (min_le_right (n/2) (Nat.sqrt m)) (min_le_right _ _)).trans (Nat.sqrt_le m)
  have hk3 : Nat.sqrt m ≤ 3*k := by
    have hN : Nat.sqrt m ≤ n := by
      have h := Nat.sqrt_le_sqrt hm
      rwa [Nat.sqrt_eq] at h
    by_cases h : n/2 ≤ Nat.sqrt m
    · rw [show k = n/2 from min_eq_left h]
      omega
    · rw [show k = Nat.sqrt m from min_eq_right (by omega)]
      omega
  by_cases hk : 0 < k
  · have h := sparse_learning_lower Alg k m q hk hk1 hk2 hs
    omega
  · omega

/-- All nontrivial degrees; the integer logarithm is a discrete version of
d log(en/d). The lower applies to bounded-error algorithms and hence exact ones. -/
theorem degree_lower_all (Alg : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (d q : ℕ) (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hs : ∀ G, DegreeBound G d → (2/3 : ℝ) ≤ Alg.prob (capacityRead G) q G) :
    d * (Nat.log 2 (n/d)+1) ≤ 192*q := by
  by_cases hsmall : 8*d ≤ n
  · let b := n/d
    let t := Nat.log 2 b - 2
    have hb : 8 ≤ b := (Nat.le_div_iff_mul_le hd).mpr hsmall
    have hlog : 3 ≤ Nat.log 2 b :=
      (Nat.le_log_iff_pow_le (by decide) (by omega : b ≠ 0)).mpr (by simpa using hb)
    have ht : 0 < t := by dsimp [t]; omega
    have hpow : 2*2^(t+1) ≤ b := by
      have hh := Nat.pow_log_le_self 2 (by omega : b ≠ 0)
      rw [← pow_succ']
      rw [show t+1+1=Nat.log 2 b by dsimp [t]; omega]
      exact hh
    have hnd : 2*d*2^(t+1) ≤ n := by
      have h := (Nat.mul_le_mul_left d hpow).trans (Nat.mul_div_le n d)
      convert h using 1 <;> ring
    have hlow := degree_learning_lower_dyadic Alg d t q hd hnd hs
    have hlog' : Nat.log 2 b + 1 ≤ 4*t := by dsimp [t]; omega
    change d*(Nat.log 2 b+1) ≤ _
    exact (Nat.mul_le_mul_left d hlog').trans (by nlinarith)
  · let k := min (n/2) d
    have hk : 0 < k := lt_min (by omega) hd
    have hkn : 2*k ≤ n := by have := min_le_left (n/2) d; omega
    have hkd : k ≤ d := min_le_right _ _
    have hdk : d ≤ 3*k := by
      by_cases h : n/2 ≤ d
      · rw [show k=n/2 from min_eq_left h]; omega
      · rw [show k=d from min_eq_right (by omega)]; omega
    have hb : n/d < 8 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    have hbpos : n/d ≠ 0 := by
      have h : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdn)
      omega
    have hlog : Nat.log 2 (n/d) < 3 :=
      (Nat.log_lt_iff_lt_pow (by decide) hbpos).mpr (by simpa using hb)
    have hlow := linear_degree_lower Alg k d q hk hkn hkd hs
    calc
      _ ≤ d*3 := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 3*k*3 := Nat.mul_le_mul_right _ hdk
      _ ≤ _ := by omega

#print axioms sparse_learning_lower
#print axioms degree_learning_lower_dyadic
#print axioms sparse_lower_all
#print axioms degree_lower_all
end Lower

end
end CutQueryComplexity.Quantum.GraphLearning
