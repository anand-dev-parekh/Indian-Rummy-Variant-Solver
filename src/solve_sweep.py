"""Sweep-by-number solver for the sets-and-runs game (any number of decks).

Same interface as the backtracking solveInduction in solve.py:

    solve_sweep(d, b) -> bool
        d: list[Card]        every card that must be placed
        b: list[list[Card]]  filled with the piles when the answer is True

Rules: a set is 3 or 4 cards of one number in different suits; a run is 3+
consecutive numbers in one suit. Aces can be low (A-2-3) or high (Q-K-A),
never K-A-2. Duplicate cards from several decks are fine.

How it works:
  * Lay the cards out as a grid: one column per number, one row per suit.
  * Sweep the columns left to right. After a column, the only thing that
    matters for the future is how many runs are open in each suit, counted
    by length: (a, b, c) = runs of length 1, length 2, and 3+.
  * At each column, each suit only chooses x = how many of its cards go to
    sets. Short runs must extend, long runs extend as far as cards allow, and
    leftovers start new runs. The cards sent to sets must split into valid
    sets (largest per-suit count <= total // 3).
  * Dominance pruning: drop any state another state is at least as good as.
  * Aces: try each way of splitting each suit's Aces between low and high.
"""
from itertools import product

from card import Card, Card_Number, Card_Suit

SUITS = list(Card_Suit)            # row order in the grid
ACE = Card_Number.ACE.value        # 14


# ---------------------------------------------------------------- set rule
def sets_ok(xs):
    """Can these per-suit counts be split into 3- or 4-card sets with no
    repeated suit? True exactly when max(xs) <= total // 3 (or total == 0).
    Relies on there being exactly 4 suits: the largest suit then always has
    at least total / 4 cards, so no separate check for pile size 4 is needed."""
    total = sum(xs)
    return total == 0 or max(xs) <= total // 3


def deal_sets(cards_by_suit):
    """Build the actual sets: line cards up grouped by suit and deal them
    round-robin into g piles. No suit has more than g cards, so no pile repeats
    a suit, and pile sizes differ by at most one (so they are all 3 or 4)."""
    cards = [c for group in cards_by_suit for c in group]
    if not cards:
        return []
    g = max(max(len(grp) for grp in cards_by_suit), -(-len(cards) // 4))
    piles = [[] for _ in range(g)]
    for i, card in enumerate(cards):
        piles[i % g].append(card)
    return piles


# ---------------------------------------------------------- one suit, one column
def suit_step(trip, m, x):
    """Per-suit transition. trip = (a, b, c) open runs of length 1, 2, 3+;
    m = copies at this number; x = cards sent to sets.
    Returns (new_trip, extended_long_runs, new_runs) or None if a short run dies."""
    a, b, c = trip
    r = m - a - b - x              # cards left after forced extensions and sets
    if r < 0:
        return None
    e = min(c, r)                  # extend as many 3+ runs as possible
    s = r - e                      # the rest start new runs
    return (s, a, b + e), e, s


# ---------------------------------------------------------------- dominance
def beats(p, q):
    """Per suit: state p is at least as good as q (no more short runs, at
    least as many runs in total)."""
    return p[0] <= q[0] and p[0] + p[1] <= q[0] + q[1] and sum(p) >= sum(q)


def frontier(states):
    """Keep only the states no other state beats (one pass: a state can only
    be beaten by one that sorts before it)."""
    order = sorted(states, key=lambda st: (sum(2 * a + b for a, b, c in st),
                                           -sum(map(sum, st))))
    kept = []
    for st in order:
        if not any(all(beats(k[i], st[i]) for i in range(len(SUITS))) for k in kept):
            kept.append(st)
    return kept


# ---------------------------------------------------------------- the sweep
def sweep(columns):
    """columns: list of per-suit copy counts, one list per column, in order.
    Returns the list of per-column choices (x per suit) for one valid path,
    or None if the cards can't all be placed."""
    n_suits = len(SUITS)
    start = ((0, 0, 0),) * n_suits
    layer = {start: None}                     # state -> (parent state, xs)
    history = []
    for ms in columns + [[0] * n_suits]:      # extra empty column closes open runs
        nxt = {}
        for st in layer:
            options = []
            for i in range(n_suits):
                opts = []
                for x in range(ms[i] + 1):
                    res = suit_step(st[i], ms[i], x)
                    if res is not None:
                        opts.append((x, res[0]))
                if not opts:
                    break
                options.append(opts)
            else:
                for combo in product(*options):
                    xs = tuple(x for x, _ in combo)
                    if sets_ok(xs):
                        new = tuple(t for _, t in combo)
                        if new not in nxt:
                            nxt[new] = (st, xs)
        if not nxt:
            return None
        kept = frontier(nxt)
        layer = {st: nxt[st] for st in kept}
        history.append(layer)
    # walk back from any surviving state (all are fully closed after the flush)
    path = []
    st = next(iter(history[-1]))
    for layer in reversed(history):
        parent, xs = layer[st]
        path.append(xs)
        st = parent
    path.reverse()
    return path[:-1]                          # drop the flush column


# ---------------------------------------------------------------- rebuild piles
def build_piles(columns_cards, path):
    """Replay the chosen path with real Card objects.
    columns_cards[col][suit] = list of Card objects in that cell."""
    n_suits = len(SUITS)
    open_runs = [[] for _ in range(n_suits)]  # per suit: list of runs (lists)
    piles = []
    for cells, xs in zip(columns_cards, path):
        set_cards = []
        for i in range(n_suits):
            pool = list(cells[i])
            runs = open_runs[i]
            short = [r for r in runs if len(r) < 3]
            long_ = [r for r in runs if len(r) >= 3]
            trip = (sum(len(r) == 1 for r in runs), sum(len(r) == 2 for r in runs), len(long_))
            _, e, s = suit_step(trip, len(pool), xs[i])
            for r in short:                   # short runs must extend
                r.append(pool.pop())
            for r in long_[:e]:               # extend e long runs
                r.append(pool.pop())
            piles.extend(long_[e:])           # the other long runs end here
            set_cards.append([pool.pop() for _ in range(xs[i])])
            new_runs = [[pool.pop()] for _ in range(s)]
            open_runs[i] = short + long_[:e] + new_runs
        piles.extend(deal_sets(set_cards))
    for runs in open_runs:                    # all remaining runs are 3+
        piles.extend(runs)
    return piles


# ---------------------------------------------------------------- public API
def solve_sweep(d: list[Card], b: list[list[Card]]) -> bool:
    if len(d) == 0:
        return True
    if len(d) < 3:
        return False

    n_suits = len(SUITS)
    suit_idx = {s: i for i, s in enumerate(SUITS)}
    cells = {}                                # (number, suit index) -> [Card]
    for card in d:
        cells.setdefault((card.card_number.value, suit_idx[card.suit]), []).append(card)

    def count(v, i):
        return len(cells.get((v, i), []))

    aces = [count(ACE, i) for i in range(n_suits)]
    # a low Ace only helps at the start of A-2-3, so at most min(A, 2s, 3s) go low
    low_limits = [min(aces[i], count(2, i), count(3, i)) for i in range(n_suits)]

    for low in product(*(range(k + 1) for k in low_limits)):
        high = [aces[i] - low[i] for i in range(n_suits)]
        columns = ([list(low)]
                   + [[count(v, i) for i in range(n_suits)] for v in range(2, ACE)]
                   + [high])
        path = sweep(columns)
        if path is None:
            continue
        # hand out the real cards column by column (Aces split between ends)
        ace_cards = [list(cells.get((ACE, i), [])) for i in range(n_suits)]
        columns_cards = ([[ace_cards[i][:low[i]] for i in range(n_suits)]]
                         + [[cells.get((v, i), []) for i in range(n_suits)] for v in range(2, ACE)]
                         + [[ace_cards[i][low[i]:] for i in range(n_suits)]])
        b.extend(build_piles(columns_cards, path))
        return True
    return False


def playable_cards(table: list[Card], hand: list[Card]):
    """Every hand card that could be added to the table on its own,
    with the resulting piles: [(card, piles), ...]."""
    out = []
    for card in hand:
        piles = []
        if solve_sweep(table + [card], piles):
            out.append((card, piles))
    return out


if __name__ == "__main__":
    d = [
        Card(Card_Suit.DIAMOND, Card_Number.SEVEN), Card(Card_Suit.DIAMOND, Card_Number.EIGHT), Card(Card_Suit.DIAMOND, Card_Number.NINE),
        Card(Card_Suit.SPADE, Card_Number.SEVEN), Card(Card_Suit.SPADE, Card_Number.EIGHT), Card(Card_Suit.SPADE, Card_Number.NINE),
        Card(Card_Suit.CLUB, Card_Number.ACE), Card(Card_Suit.CLUB, Card_Number.TWO), Card(Card_Suit.CLUB, Card_Number.THREE),
        Card(Card_Suit.CLUB, Card_Number.FIVE), Card(Card_Suit.CLUB, Card_Number.SIX),
        Card(Card_Suit.CLUB, Card_Number.FOUR),
        Card(Card_Suit.HEART, Card_Number.FOUR),
        Card(Card_Suit.SPADE, Card_Number.FOUR),
        Card(Card_Suit.DIAMOND, Card_Number.FOUR),
    ]
    board = []
    print(solve_sweep(d, board))
    for pile in board:
        print("  ".join(f"{c.card_number.name} {c.suit.name}" for c in pile))
