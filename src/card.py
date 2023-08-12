from enum import Enum

class Card_Number(Enum):
    ACE_LOW = 0
    ONE = 1
    TWO = 2
    THREE = 3
    FOUR = 4
    FIVE = 5
    SIX = 6
    SEVEN = 7
    EIGHT = 8
    NINE = 9
    TEN = 10
    JACK = 11
    QUEEN = 12
    KING = 13
    ACE = 14

class Card_Suit(Enum):
    HEART = 1
    DIAMOND = 2
    SPADE = 3
    CLUB = 4
    

class Card:
    def __init__(self, suit: Card_Suit, card_number: Card_Number):
        self.suit = suit
        self.card_number = card_number

    def print(self):
        print(str(self.suit) + " " + str(self.card_number))
