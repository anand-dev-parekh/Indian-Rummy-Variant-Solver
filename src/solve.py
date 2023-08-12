import itertools
from card import Card, Card_Suit, Card_Number

"""

let c be the Card object, d be an array of cards in the pile, and b be the arranged piles of cards.


c: Card
d: [Card]
b: [[Card], [Card]] 


if d is 0 return true

If d is less than 3 return false

Sort the array d by Card.card_number THEN card_type

    
    # We will let x, y and z be arbitary cards in the sorted list

    * Check for all combinations where c, x, and y have the same card_number but distinct suit
    * Check for combination where c, x, y, and z have the same card_number but distinct suit


    #We will let x...z be arbitary cards in the sorted list

    *Check for all combinations where c, x..z have the same suit but connecting card_numbers
    *This will be run for length of 3=>14


"""

def solveInduction(d: list[Card], b: list[list[Card]]):
    if len(d) == 0:
        return True

    if len(d) < 3:
        return False

    """
    # Check for combinations where c, x, and y have the same card_number but distinct suit
    for c in d:
        for x in d:
            if x.card_number == c.card_number and x.suit != c.suit:
                for y in d:
                    if y.card_number == c.card_number and y.suit != c.suit and y.suit != x.suit:
                        d.remove(x)
                        d.remove(y)
                        d.remove(c)
                        b.append([x, y, c])

                        if solveInduction(d, b):
                            return True
                    
                        d.append(x)
                        d.append(y)
                        d.append(c)
                        b.remove([x, y, c])
    """    

    # Check for combinations where c, x, y, and z have the same card_number but distinct suit
    for c in d:
        for x in d:
            if x.card_number == c.card_number and x.suit != c.suit:
                for y in d:
                    if y.card_number == c.card_number and y.suit != c.suit and y.suit != x.suit:

                        b.append([x, y, c])
                    
                        remaining_cards = [card for card in d if card is not x and card is not y and card is not c]
                        if solveInduction(remaining_cards, b):
                            return True
                    
                        b.remove([x, y, c])
                        for z in d:
                            if z.card_number == c.card_number and z.suit != c.suit and z.suit != x.suit and z.suit != y.suit:
                                b.append([x, y, z, c])

                                remaining_cards = [card for card in d if card is not x and card is not y and card is not c and card is not z]
                                if solveInduction(d, b):
                                    return True
                    
                                b.remove([x, y, z, c])

    # Check for combinations where c, x..z have the same suit but connecting card_numbers
    for length in range(3, 14):  # Lengths from 3 to 13
        for combination in itertools.combinations(d, length):

            suits = {card.suit for card in combination}

            if len(suits) == 1:  # All cards have the same suit
                card_numbers = {card.card_number.value for card in combination}

                if len(card_numbers) == length:  # Ensure unique card numbers
                    if max(card_numbers) - min(card_numbers) == length - 1:

                        remaining_cards = [card for card in d if card not in combination]
                        if solveInduction(remaining_cards, b):
                            pile = list(combination)  # Convert combination to a list
                            b.append(pile)
                            return True

  
    return False


if __name__ == "__main__":
    


    d = [

        Card(Card_Suit.HEART, Card_Number.THREE), Card(Card_Suit.HEART, Card_Number.ONE), Card(Card_Suit.HEART, Card_Number.TWO),  


        Card(Card_Suit.HEART, Card_Number.SEVEN), Card(Card_Suit.HEART, Card_Number.FIVE), Card(Card_Suit.HEART, Card_Number.SIX),  
        Card(Card_Suit.HEART, Card_Number.SEVEN), Card(Card_Suit.SPADE, Card_Number.SEVEN), Card(Card_Suit.CLUB, Card_Number.SEVEN), 




         ]

    board = []
    s = solveInduction(d, board)
    print(s)


    for pile in board:
        for card in pile:
            print(str(card.suit) + " " + str(card.card_number))

        print("\n\n")
