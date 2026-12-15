# Horizon-free tabular reinforcement learning is harder than contextual bandits

[Paper (PDF)](horizon-free.pdf) · [Lean 4 formalization](lean/README.md) · [Theorem statements](lean/HorizonFree/Statements.lean)

We rule out the contextual bandit regret bound of $O(\sqrt{SAK})$ for time-homogeneous tabular RL with episode returns in $[0,1]$. The separation holds in expectation and with probability at least $0.9$, and extends to CVaR.
