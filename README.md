# Card Game Solver

A solver for a card game my family plays, a variation of Indian Rummy. Give it the
cards on the table and the cards in your hand, and it finds every card you can play
and shows how to rearrange the table to fit it.

The algorithm behind it is **[proved correct in Lean 4](#the-proof)**.

## Example

Say the table has the run 4♥ 5♥ 6♥ and the set 7♥ 7♦ 7♠ 7♣. Can you play 8♥? Yes, if
you move 7♥ from the set to the run:

```
> a 4h 5h 6h 7h 7d 7s 7c
> h 8h kc 2d
> s

Playable:  1) 8♥

Played 8♥. Arrangement:
   Set  7♦ 7♠ 7♣
   Run  4♥ 5♥ 6♥ 7♥ 8♥
```

## The game

Get rid of all the cards in your hand to win.

On your turn, do one of these:

- **Play one card** from your hand onto the table. You may rearrange the whole table,
  as long as every card on it ends up in a valid meld.
- **Play a whole meld** (a valid set or run) from your hand.
- **Pick up a card** if you can't play.

A **meld** is one of these:

| Meld | Rule | Example |
|---|---|---|
| **Set** | 3 or 4 cards of the same number, all different suits | 7♥ 7♦ 7♠ |
| **Run** | 3 or more consecutive numbers in one suit | 4♥ 5♥ 6♥ |

Aces can be low (A-2-3) or high (Q-K-A), but runs don't wrap around (no K-A-2). Any
number of decks can be used, so duplicate cards are fine.

The solver looks for single cards to play. It doesn't look for whole melds in your hand.

## Running it

You need Python 3.9+ and `colorama`:

```sh
pip install colorama
cd src
python main.py
```

| Command | What it does |
|---|---|
| `a <cards>` | Add cards to the table |
| `h <cards>` | Add cards to your hand |
| `r <cards>` / `rt <cards>` | Remove cards from your hand / the table |
| `s` | Find every card you can play |
| `u` | Undo |
| `n` | New game |
| `c` | Clear the screen |
| `?` | Help |
| `q` | Quit |

Cards are a number and a suit in any case: `7h`, `10d`, `QS`, or `7 hearts`.

## How it works

My first solver (`solve.py`) was a backtracking search, which takes exponential time in
the worst case. The current one (`solve_sweep.py`) sweeps through the numbers from low
Ace to high Ace instead.

After each number, all that matters is how many runs are open in each suit, and whether
each has 1, 2, or 3+ cards. At each number, the solver chooses how many cards of each
suit go to sets; the rest extend runs or start new ones. Three shortcuts keep it fast:

- **Pruning:** drop any state that another is at least as good as.
- **Forced extensions:** extend 3+ card runs as far as the cards allow.
- **Capped low Aces:** only try as many low Aces as could start an A-2-3.

## The proof

`SweepProof/` has a Lean 4 version of the algorithm and a proof that it's correct, with
all three shortcuts, any number of decks, and low and high Aces:

```lean
theorem solve_correct (t : Table) : solve t = true ↔ Solvable t
```

It answers yes **exactly when** the cards can be arranged into valid melds. You only have
to trust Lean and the definitions behind this statement: the rules in `Spec.lean` and
the program in `Solver.lean`.

**What it doesn't cover:**

- The Python code itself. The two versions agreed on 400 random tables, but that's a
  test, not a proof.
- The arrangement the solver prints. Only the yes/no answer is proved.

To check it yourself, [install Lean](https://lean-lang.org/install/), then run:

```sh
cd SweepProof
lake exe cache get   # downloads a prebuilt Mathlib
lake build
```

## Repo layout

```
src/
  main.py          interactive command line
  solve_sweep.py   the solver
  solve.py         the original backtracking solver
  card.py          card types
SweepProof/
  SweepProof/
    Spec.lean      the rules of the game: start here
    Examples.lean  sanity checks for the rules
    Sets.lean      when cards can be split into sets
    Sweep.lean     the plain algorithm, proved correct
    Dominance.lean pruning and forced extensions are safe
    LowAces.lean   capping low Aces is safe
    Solver.lean    the full solver and the final theorem
    WarmUp.lean    a small practice proof
```

## License

[GPL-3.0](LICENSE)
