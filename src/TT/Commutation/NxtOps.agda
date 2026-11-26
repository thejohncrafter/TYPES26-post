module TT.Commutation.NxtOps where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.Commutation.GenericLemma
open import TT.Commutation.NxtWkn
open import TT.Commutation.NxtSub
open import TT.Commutation.NxtRew

nxt-ops-ctx
  : {knd : OpKnd}
  → (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → Δ [ wkn T ⧺ te ] [ (σ , T) ⧺ (te [ wkn T ]) ]
  ≅ Δ [ σ     ⧺ te ] [ wkn (T [ σ ]) ⧺ (te [ σ ]) ]
nxt-ops-ctx {Wkn} = nxt-wkn-ctx
nxt-ops-ctx {Sub} = nxt-sub-ctx
nxt-ops-ctx {Rew} = nxt-rew-ctx

nxt-ops-typ
  : {knd : OpKnd}
  → {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → A [ wkn T ⧺ te ] [ (σ , T) ⧺ (te [ wkn T ]) ]
  ≅ A [ σ     ⧺ te ] [ wkn (T [ σ ]) ⧺ (te [ σ ]) ]
nxt-ops-typ {Wkn} = nxt-wkn-typ
nxt-ops-typ {Sub} = nxt-sub-typ
nxt-ops-typ {Rew} = nxt-rew-typ

nxt-ops-trm
  : {knd : OpKnd}
  → {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → t [ wkn T ⧺ te ] [ (σ , T) ⧺ (te [ wkn T ]) ]
  ≅ t [ σ     ⧺ te ] [ wkn (T [ σ ]) ⧺ (te [ σ ]) ]
nxt-ops-trm {Wkn} = nxt-wkn-trm
nxt-ops-trm {Sub} = nxt-sub-trm
nxt-ops-trm {Rew} = nxt-rew-trm
