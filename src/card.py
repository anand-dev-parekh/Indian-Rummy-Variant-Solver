from enum import Enum

class Card_Number(Enum):
    TWO = 2
    THREE = 3
    FOUR = 4
    FIVE = 5
    SIX = 6
    SEVEN = 7
    EIGHT = 8
    NINE= 9
    TEN = 10
    JACK = 11
    QUEEN = 12
    KING = 13
    ACE = 14
    

    @classmethod
    def from_int(cls, value):
        for enum_value in cls:
            if enum_value.value == value:
                return enum_value
        raise ValueError(f"No matching Card_Number for value {value}")


class Card_Suit(Enum):
    HEART = 1
    DIAMOND = 2
    SPADE = 3
    CLUB = 4
 
    @classmethod
    def from_int(cls, value):
        for enum_value in cls:
            if enum_value.value == value:
                return enum_value
        raise ValueError(f"No matching Card_Number for value {value}")

   

class Card:
    def __init__(self, suit: Card_Suit, card_number: Card_Number):
        self.suit = suit
        self.card_number = card_number

    def print(self):
        print(str(self.suit) + " " + str(self.card_number))



